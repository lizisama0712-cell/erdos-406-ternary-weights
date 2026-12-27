/* 直接检验原始 t 的乘积权重。与 fold.c 的逆单位根搜索相互独立。
   用正负四位块和居中进位，不需要除以乘数。 */
#ifdef SHORT_HEADERS
extern int printf(const char *, ...);
extern int fflush(void *);
extern int atoi(const char *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long I;
typedef unsigned long long U;
typedef __int128 Wide;
typedef unsigned char Byte;
typedef unsigned short Mask;
enum {
    B=4, Q=81, HALF=40, CLEAN=16, PREC=216, N=112, T=9,
    MAXC=19690, TENTRITS=59049
};
#define HIGH 1853020188851841LL
#ifndef TRIGGER
#define TRIGGER 4
#endif

typedef struct { Byte x[N]; } Num;
typedef struct { short tail; Byte delta; } Jump;
typedef struct { signed char block, move; } Choice;
typedef struct { Num y; int used; unsigned carry; } Node;

static Num powers[2][B*N], roots[5], mult[N][Q];
static Node stack[N];
static int path[N], saved[N], head, saved_head, saved_end;
static int start, finish, width, best, k, s, a, r, budget;
static int radix[B+1], bad[Q], active=-1, small, half;
static Wide m, big_step[B+1];
static Byte wt[TENTRITS];
static Choice allowed[Q][CLEAN];
static Jump jump[MAXC][Q];
static Mask possible[MAXC][Q][B];
static U nodes, ends, restored;

static void error(const char *why) {
    printf("ERROR %s (k=%d s=%d a=%d r=%d)\n",why,k,s,a,r);
    exit(2);
}

/* 用平衡位的最低十位计算权重。 */
static int weight(Wide x) {
    if(x<0) x=-x;
    int w=0;
    while(x>=(Wide)0x7FFFFFFFFFFFFFFFLL) {
        int d=(int)(x%TENTRITS);
        int up=d>TENTRITS/2;
        w+=wt[up?TENTRITS-d:d];
        x=x/TENTRITS+up;
    }
    U t=(U)x;
    while(t>=TENTRITS) {
        int d=(int)(t%TENTRITS);
        int up=d>TENTRITS/2;
        w+=wt[up?TENTRITS-d:d];
        t=t/TENTRITS+up;
    }
    return w+wt[(int)t];
}

/* M*v = low + 3^j*c。附加 d 后，仅需把 c+M*d 分成 f 位和新进位。
   先提取 3^k 中能整除 3^f 的部分，避免计算超出有符号 128 位的积。 */
static Wide transition(Wide c,int d,int f,int *delta) {
    Wide q=radix[f], t=k>=f ? c-s*d : c+m*d;
    Wide x=t/q;
    int v=(int)(t%q);
    if(v>radix[f]/2) { v-=radix[f]; x++; }
    if(v< -radix[f]/2) { v+=radix[f]; x--; }
    x+=big_step[f]*d;
    *delta=wt[v<0?-v:v]+weight(x)-weight(c);
    if(*delta<0 || *delta>2*f || (k && (*delta%2)) || 2*x>m || 2*x< -m)
        error("invalid transfer");
    return x;
}

static void make_carries(void) {
    radix[0]=1;
    for(int j=1;j<=B;j++) radix[j]=radix[j-1]*3;
    if(radix[B]!=Q || (I)Q*Q*Q*Q*Q*Q*Q*Q!=HIGH) error("radix");
    for(int i=1;i<TENTRITS;i++) wt[i]=(i%3!=0)+wt[(i+1)/3];
    for(int i=0;i<Q;i++) {
        int j=0,x=i;
        while(j<B && x%3!=2) { x/=3; j++; }
        bad[i]=j;
    }
    Wide v=1;
    for(int i=0;i<k;i++) v*=3;
    m=v-s;
    for(int f=1;f<=B;f++) big_step[f]=v/radix[f];
    small=k<=9;
    if(!small) return;
    half=(int)(m/2);
    if(2*half>=MAXC) error("carry table");
    for(int c=-half;c<=half;c++) for(int d=-HALF;d<=HALF;d++) {
        int diff;
        int t=(int)transition(c,d,B,&diff);
        jump[c+half][d+HALF]=(Jump){(short)t,(Byte)diff};
    }
}

static void mul(Num *out,const Num *x,const Num *y,int size) {
    unsigned t[N]={0};
    for(int i=0;i<size;i++) if(x->x[i]) {
        unsigned c=x->x[i];
        for(int j=0;j<size-i;j++) t[i+j]+=c*y->x[j];
    }
    unsigned carry=0;
    for(int j=0;j<size;j++) {
        carry+=t[j];
        out->x[j]=(Byte)(carry%Q);
        carry/=Q;
    }
}

static void make_factors(void) {
    for(int i=0;i<N;i++) {
        powers[0][0].x[i]=Q-1;
        powers[1][0].x[i]=HALF;
    }
    powers[0][0].x[0]--;
    for(int b=0;b<2;b++) {
        for(int i=1;i<B*N;i++) {
            Num v;
            Num *z=&powers[b][i-1];
            mul(&v,z,z,N);
            mul(&powers[b][i],&v,z,N);
        }
        for(int h=1;h<N;h++) {
            Num *y=&powers[b][B*h-1];
            if(y->x[0]!=1 || y->x[h]%3!=(b?1:2)) error("normalization");
            for(int j=1;j<h;j++) if(y->x[j]) error("bad order");
            mult[h][HALF].x[0]=1;
            for(int i=1;i<=HALF;i++) {
                int d=(b?-i:i);
                mul(&mult[h][HALF+d],&mult[h][HALF+d+(b?1:-1)],y,N);
            }
        }
    }
    roots[0].x[0]=1;
    roots[1].x[0]=4;
    roots[2].x[0]=256%Q;
    roots[2].x[1]=256/Q;
    roots[3]=powers[1][0];
    roots[4]=powers[1][1];
}

/* 截距和入进位确定了合法输入以及各预算能保留哪些输入。 */
static void set_slope(int slope) {
    if(active==slope) return;
    active=slope;
    for(int z=0;z<Q;z++) {
        int i=0;
        for(int d=-HALF;d<=HALF;d++) {
            int x=z+d*slope+Q*Q;
            if(bad[x%Q]<B) continue;
            if(i>=CLEAN) error("excess choices");
            allowed[z][i++]=(Choice){(signed char)d,(signed char)(x/Q-Q)};
        }
        if(i!=CLEAN) error("incomplete choices");
    }
    if(!small) return;
    for(int row=0;row<=2*half;row++) for(int z=0;z<Q;z++) {
        unsigned masks[B+1]={0};
        for(int i=0;i<CLEAN;i++) {
            Jump j=jump[row][HALF+allowed[z][i].block];
            masks[k?j.delta/2:j.delta]|=1u<<i;
        }
        unsigned all=0;
        for(int w=0;w<B;w++) {
            all|=masks[w];
            possible[row][z][w]=(Mask)all;
        }
    }
}

/* 给每一层保存已确定的普通四位块和下一列的进位。 */
static void extend(int h,int n) {
    Node *b=&stack[h];
    if(b->used>=n) return;
    if(h<=start || n>finish) error("state precision");
    int u=h-1;
    extend(u,n);
    const Byte *x=stack[u].y.x, *f=mult[u][HALF+path[u]].x+u;
    if(!b->used) {
        for(int i=0;i<u;i++) b->y.x[i]=x[i];
        b->used=u;
        b->carry=0;
    }
    unsigned c=b->carry;
    for(int i=b->used;i<n;i++) {
        c+=x[i];
        for(int j=0;j<=i-u;j++) c+=(unsigned)x[j]*f[i-u-j];
        b->y.x[i]=(Byte)(c%Q);
        c/=Q;
    }
    b->used=n;
    b->carry=c;
}

static void update(int end,int pos) {
    int relative=pos-r-1;
    if(relative<0 || relative>=PREC) error("rejecting position");
    if(relative<=best) return;
    best=relative;
    saved_head=head;
    saved_end=end;
    for(int i=start;i<end;i++) saved[i]=path[i];
}

/* 没有完整的下一块时，必要时逐个找出块内最晚的拒绝位置。 */
static void stop_at(int h,int z,int left,Wide c) {
    ends++;
    if(best>=B*h-r-1+B-1) return;
    for(int d=-HALF;d<=HALF;d++) {
        int b=bad[(z+d*active+Q*Q)%Q];
        if(B*h+b-r-1<=best) continue;
        int diff;
        transition(c,d,B,&diff);
        if(diff>left) continue;
        if(b==B) error("missed branch");
        path[h]=d;
        update(h+1,B*h+b);
    }
}

static void search(int h,int left,Wide c);
static void walk(int base,int h,int end,int left,Wide c,U z,I slope) {
    nodes++;
    int low=(int)(z%Q);
    int room=k?left/2:left;
    unsigned mask=small && room<B ? possible[(int)c+half][low][room] : 65535u;
    I offset=(I)(z/Q)+(HALF+1)*HIGH;
    int found=0;
    for(;mask; mask&=mask-1) {
        Choice op=allowed[low][__builtin_ctz(mask)];
        Wide nextc;
        int b;
        if(small) {
            Jump j=jump[(int)c+half][HALF+op.block];
            b=left-j.delta;
            nextc=j.tail;
        } else {
            int diff;
            nextc=transition(c,op.block,B,&diff);
            b=left-diff;
            if(b<0) continue;
        }
        found=1;
        path[h]=op.block;
        U next=(U)(offset+op.move+slope*op.block);
        if(h+1<end) {
            if(b || nextc) {
                walk(base,h+1,end,b,nextc,next,slope);
                continue;
            }
            int j=h+1;
            while(j<end && bad[next%Q]==B) {
                path[j]=0;
                next/=Q;
                j++;
            }
            if(j<end) { update(h+1,B*j+bad[next%Q]); continue; }
        }
        for(int i=base+1;i<=end;i++) stack[i].used=0;
        restored++;
        search(end,b,nextc);
    }
    if(!found) stop_at(h,low,left,c);
}

static void search(int h,int left,Wide c) {
    if(h>=finish) error("surviving branch");
    if(!left && !c) {
        for(int i=h;i<finish;i++) {
            extend(h,i+1);
            int b=bad[stack[h].y.x[i]];
            if(b<B) { update(h,B*i+b); return; }
        }
        error("surviving zero tail");
    }
    int len=1;
    if(left<=TRIGGER) len=h<T?h:T;
    if(h+len>finish) len=finish-h;
    extend(h,h+len);
    const Byte *x=stack[h].y.x, *u=mult[h][HALF+1].x+h;
    U y=0, v=0, p=1;
    unsigned carry=0;
    for(int i=0;i<len;i++) {
        for(int j=0;j<=i;j++) carry+=(unsigned)x[j]*u[i-j];
        y+=(U)x[h+i]*p;
        v+=(carry%Q)*p;
        carry/=Q;
        p*=Q;
    }
    if((int)(v%Q)!=active) error("slope changed");
    walk(h,h,h+len,left,c,y,(I)(v/Q));
}

static void solve(int idx) {
    start=(r+1)/B+1;
    width=B*start-r-1;
    finish=start+(PREC-width)/B;
    if(finish>=N) error("capacity");
    nodes=ends=restored=0;
    best=-1;
    for(int b=0;b<=1;b++) {
        Num y=roots[idx];
        for(int u=1;u<=radix[width]/2;u++) {
            mul(&y,&y,&powers[b][r],finish);
            if(u%3==0) continue;
            head=b?-u:u;
            int spent;
            Wide c=transition(0,head,width,&spent);
            if(spent>budget) continue;
            int j=0;
            while(j<start && bad[y.x[j]]==B) j++;
            if(j<start) { update(start,B*j+bad[y.x[j]]); continue; }
            stack[start].y=y;
            stack[start].used=finish;
            set_slope((int)y.x[0]*mult[start][HALF+1].x[start]%Q);
            search(start,budget-spent,c);
        }
    }
    if(best<0) error("no candidate");
    printf("%d,%d,%d,%d,%d,%d,%llu,%llu,%llu,%d",budget,k,s,a,r,best,nodes,ends,restored,saved_head);
    for(int i=start;i<saved_end;i++) printf(" %d",saved[i]);
    printf("\n");
    fflush(0);
}

int main(int argc,char **argv) {
    if(argc!=7) {
        printf("Usage: prefix budget k sign center first_r last_r\n");
        return 1;
    }
    budget=atoi(argv[1]); k=atoi(argv[2]); s=atoi(argv[3]); a=atoi(argv[4]);
    int lo=atoi(argv[5]),hi=atoi(argv[6]), centers[]={0,2,8,-1,-3}, idx=0;
    while(idx<5 && centers[idx]!=a) idx++;
    if(idx==5 || lo<(idx==2||idx==3?3:2) || hi>PREC+1 || lo>hi ||
       k<0 || k>78 || (k==0 ? s!=0 : ((s!=1 && s!=-1) || budget%2)) ||
       budget<2 || budget>24) error("arguments");
    make_carries();
    make_factors();
    for(r=lo;r<=hi;r++) solve(idx);
    return 0;
}
