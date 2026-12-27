/* 检查第 406 题的平衡三进制权重界。所有运算都是整数运算。 */
#ifdef SHORT_HEADERS
/* Lean 自带的精简版 Clang 没有 stdio.h。 */
extern int printf(const char *, ...);
extern int fflush(void *);
extern int atoi(const char *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long u64;
typedef long long i64;
typedef unsigned short digit;

enum {
    B = 6, Q = 729, D = 364, A = 64, P = 216, L = P / B,
    MAXH = 2 * L + 2, N = MAXH + L + 1, SPAN = 6
};
#define Q5 205891132094649LL
#ifndef SWITCH
#define SWITCH 5
#endif
typedef struct { digit x[N]; } Number;
typedef struct {
    short d, adjust;
    unsigned char cost;
} Option;
typedef struct {
    Option choice[A];
    int count[B+1];
    int fallback[B+1], fail[B+1];
} Row;

static Number powers[2][B*MAXH+1], roots[5];
static digit step[MAXH+1][Q][L+1];
static int cost[Q], first[Q], pow3[B+1];
static Row tab[Q];
static int last_slope = -1, root_h, limit, r, prefix, center, wt;
static int path[MAXH], best_path[MAXH], root_d, best_d, best, best_end;
static u64 outer, affine, renew, leaves;

/* 维护每个结点按需计算出的幂的低位和下一次卷积的进位。 */
static Number states[MAXH+1];
static unsigned ready[MAXH+1], carry[MAXH+1];

static void die(const char *what) {
    printf("ERROR %s (a=%d r=%d w=%d)\n", what, center, r, wt);
    exit(2);
}
static int balanced_weight(int x) {
    if (x < 0) x = -x;
    int w=0;
    while (x) {
        w += (x%3 != 0);
        x = (x+1)/3;
    }
    return w;
}

/* 固定精度下的普通竖式乘法。输入可与输出重合。 */
static void product(Number *out, const Number *x, const Number *y, int n) {
    Number t;
    unsigned c=0;
    for(int i=0;i<n;i++) {
        for(int j=0;j<=i;j++) c += (unsigned)x->x[j]*y->x[i-j];
        t.x[i]=c%Q;
        c/=Q;
    }
    for(int i=0;i<n;i++) out->x[i]=t.x[i];
}
static void init(void) {
    pow3[0]=1;
    for(int i=0;i<B;i++) pow3[i+1]=pow3[i]*3;
    if (pow3[B]!=Q || (u64)Q*Q*Q*Q*Q!=Q5) die("radix");
    for(int i=0;i<Q;i++) {
        cost[i]=balanced_weight(i-D);
        int t=i, j=0;
        while(j<B && t%3!=2) { j++; t/=3; }
        first[i]=j;
    }
    /* -2 以及其逆元 -1/2 在模 Q^N 下的表示。 */
    for(int i=0;i<N;i++) {
        powers[0][0].x[i]=Q-1;
        powers[1][0].x[i]=D;
    }
    powers[0][0].x[0]--;
    for(int sign=0;sign<2;sign++) {
        for(int i=1;i<=B*MAXH;i++) {
            Number t, *prev=&powers[sign][i-1];
            product(&t,prev,prev,N);
            product(&powers[sign][i],&t,prev,N);
        }
    }
    roots[0].x[0]=1;
    roots[1].x[0]=4;
    roots[2].x[0]=256;
    roots[3]=powers[1][0];
    roots[4]=powers[1][1];
    for(int h=1;h<=MAXH;h++) {
        for(int s=0;s<2;s++) {
            const Number *u=&powers[s][B*h-1];
            if(u->x[0]!=1 || u->x[h]%3!=(s?1:2)) die("unit");
            for(int i=1;i<h;i++) if(u->x[i]) die("lift");
            for(int k=1;k<=D;k++) {
                /* (1+Q^h v)(1+Q^h u) = 1+Q^h (v+u+Q^h vu) */
                digit *cur=step[h][D+(s?-k:k)];
                digit *prev=step[h][D+(s?1-k:k-1)];
                unsigned c=0;
                for(int i=0;i<=L;i++) {
                    c += (unsigned)prev[i] + u->x[h+i];
                    for(int j=0;j<=i-h;j++) c += (unsigned)prev[j]*u->x[i-j];
                    cur[i]=c%Q;
                    c/=Q;
                }
            }
        }
    }
}

/* 对每个截距，列出恰好 64 个能通过一整块的平衡输入，按权重排序。
   没有整块可通过时，保存块内能坚持最久的输入以给出精确极值。 */
static void prepare(int slope) {
    if(slope==last_slope) return;
    last_slope=slope;
    for(int z=0;z<Q;z++) {
        Row *t=&tab[z];
        int n=0, fail=-1, fb=0;
        for(int w=0;w<=B;w++) {
            for(int d=-D;d<=D;d++) {
                if(cost[d+D]!=w) continue;
                int x=z+slope*d+Q*Q;
                int j=first[x%Q];
                if(j>fail) { fail=j; fb=d; }
                if(j!=B) continue;
                if(n==A) die("too many block inverses");
                t->choice[n++]=(Option){(short)d,(short)(x/Q-Q),(unsigned char)w};
            }
            t->count[w]=n;
            t->fallback[w]=fb;
            t->fail[w]=fail;
        }
        if(n!=A) die("missing block inverses");
    }
}

/* 状态 h 对应已经固定了输出位置 0,...,6h-1。
   extend(h,n) 精确构造该状态模 Q^n 的值。 */
static void extend(int h, int n) {
    if((int)ready[h]>=n) return;
    if(h<=root_h || n>limit) die("precision");
    int m=h-1;
    extend(m,n);
    digit *y=states[h].x;
    const digit *x=states[m].x, *v=step[m][D+path[m]];
    if(ready[h]==0) {
        for(int i=0;i<m;i++) y[i]=x[i];
        ready[h]=m;
        carry[h]=0;
    }
    unsigned c=carry[h];
    for(int i=(int)ready[h];i<n;i++) {
        c+=x[i];
        for(int j=0;j<=i-m;j++) c+=(unsigned)x[j]*v[i-m-j];
        y[i]=c%Q;
        c/=Q;
    }
    ready[h]=n;
    carry[h]=c;
}
static void hit(int end, int absolute) {
    int ix=absolute-r-1;
    if(ix<=best) return;
    if(ix<0 || ix>=P) die("index");
    best=ix;
    best_end=end;
    best_d=root_d;
    for(int i=root_h;i<end;i++) best_path[i]=path[i];
}
static void search(int h, int w);

/* 与 sieve.c 共用的枚举原理。此版本可用两块联合表提前拒绝。
   r>=11 时所有 Y 的低 12 位相同。每个拦截项 z 的一比特对应
   tab[z%Q] 中的一种首块输入。只有剩余预算还能读完下一块时才置位。 */
enum { SIZE=Q*Q };
static int fingerprint=-1;
static u64 allowed[SIZE][SWITCH];

static void init_masks(int slope) {
    fingerprint=slope;
    for(int z=0;z<SIZE;z++) {
        const Row *t=&tab[z%Q];
        u64 accum[SWITCH+1]={0};
        for(int i=0;i<A;i++) {
            Option a=t->choice[i];
            int next=(z/Q+(slope/Q)*a.d+a.adjust+(D+1)*Q)%Q;
            int need=a.cost+tab[next].choice[0].cost;
            if(need<=SWITCH) accum[need]|=(u64)1<<i;
        }
        for(int w=1;w<=SWITCH;w++) {
            accum[w]|=accum[w-1];
            allowed[z][w-1]=accum[w];
        }
    }
}

/* 在 h>=6 的入口，高 36 个三进制位是下一段输入的仿射函数。
   z 可保留 Q^剩余长度的任何非负代表。偏置 365*Q^5 防止负数。 */
static void packet(int start, int h, int end, int w, u64 z, i64 s) {
    affine++;
    Row *t=&tab[z%Q];
    int n=t->count[w];
    u64 mask;
    /* 有已知更好或等长的见证时才允许跳过未能读完两块的候选。 */
    if(fingerprint>=0 && h+2<=end && B*(h+2)<=best+r+2) {
        mask=allowed[z%SIZE][w-1];
        if(!mask) return;
    } else if(!n) {
        path[h]=t->fallback[w];
        hit(h+1,B*h+t->fail[w]);
        return;
    } else {
        mask=~(u64)0>>(64-n);
    }
    i64 q=(i64)(z/Q)+(D+1)*Q5;
    while(mask) {
        int i=__builtin_ctzll(mask);
        mask &= mask-1;
        Option a=t->choice[i];
        int b=w-a.cost;
        u64 next=(u64)(q+a.adjust+s*a.d);
        path[h]=a.d;
        if(b && h+1<end) {
            packet(start,h+1,end,b,next,s);
            continue;
        }
        int j=h+1;
        if(!b) {
            leaves++;
            for(;j<end;j++) {
                int k=first[next%Q];
                if(k!=B) { hit(h+1,B*j+k); break; }
                next/=Q;
            }
            if(j<end) continue;
        }
        /* 仍有可能存活时，恢复准确的全精度状态。剩余预算为零时，
           已显式检查的零块不会改变幂，但需在路径中保留。 */
        renew++;
        for(int p=h+1;p<end;p++) path[p]=0;
        for(int p=start+1;p<=end;p++) ready[p]=0;
        search(end,b);
    }
}
static void search(int h, int w) {
    if(h>=limit) die("survivor");
    outer++;
    if(!w) {
        for(int i=h;i<limit;i++) {
            extend(h,i+1);
            int j=first[states[h].x[i]];
            if(j<B) { hit(h,B*i+j); return; }
        }
        die("zero tail survivor");
    }
    if(w<=SWITCH && h>=SPAN) {
        int len=limit-h<SPAN?limit-h:SPAN;
        extend(h,h+len);
        const digit *y=states[h].x, *u=step[h][D+1];
        u64 z=0, slope=0, place=1;
        unsigned c=0;
        for(int i=0;i<len;i++) {
            for(int j=0;j<=i;j++) c+=(unsigned)y[j]*u[i-j];
            z+=place*y[h+i];
            slope+=place*(c%Q);
            c/=Q;
            place*=Q;
        }
        if((int)(slope%Q)!=last_slope) die("slope");
        if(r>=2*B-1 && len>=2) {
            int key=(int)(slope%SIZE);
            if(fingerprint<0) init_masks(key);
            if(key!=fingerprint) die("fingerprint changed");
        }
        packet(h,h,h+len,w,z,(i64)(slope/Q));
        return;
    }
    extend(h,h+1);
    Row *t=&tab[states[h].x[h]];
    int budget=w<B?w:B;
    int n=t->count[budget];
    if(!n) {
        path[h]=t->fallback[budget];
        hit(h+1,B*h+t->fail[budget]);
        return;
    }
    for(int i=0;i<n;i++) {
        Option a=t->choice[i];
        path[h]=a.d;
        ready[h+1]=0;
        search(h+1,w-a.cost);
    }
}

static void one_case(int idx) {
    fingerprint=-1;
    best=-1;
    outer=affine=renew=leaves=0;
    root_h=(r+1)/B+1;
    prefix=B*root_h-r-1;
    limit=root_h+(P-prefix)/B;
    ready[root_h]=limit;
    if(limit>MAXH) die("bad limit");
    Number y[2]={roots[idx],roots[idx]};
    int budget=wt-balanced_weight(center);
    for(int k=1;k<=pow3[prefix]/2;k++) {
        for(int s=0;s<2;s++) {
            product(&y[s],&y[s],&powers[s][r],limit);
            if(k%3==0 || balanced_weight(k)>budget) continue;
            root_d=s?-k:k;
            int i=0;
            while(i<root_h && first[y[s].x[i]]==B) i++;
            if(i<root_h) {
                hit(root_h,B*i+first[y[s].x[i]]);
                continue;
            }
            states[root_h]=y[s];
            prepare((unsigned)y[s].x[0]*step[root_h][D+1][0]%Q);
            search(root_h,budget-balanced_weight(k));
        }
    }
    if(best<0) die("empty case");
    printf("%d,%d,%d,%d,%d,%d,%llu,%llu,%llu,%llu,%d",wt,center,r,prefix,(limit*B-r-1),best,outer,affine,renew,leaves,best_d);
    for(int h=root_h;h<best_end;h++) printf(" %d",best_path[h]);
    printf("\n");
    fflush(0);
}
int main(int argc, char **argv) {
    if(argc!=5) {
        printf("Usage: paired weight center first_r last_r\n"); return 1;
    }
    wt=atoi(argv[1]);
    center=atoi(argv[2]);
    int lo=atoi(argv[3]), hi=atoi(argv[4]);
    const int centers[]={0,2,8,-1,-3};
    int k=0;
    while(k<5 && centers[k]!=center) k++;
    if(k==5 || lo<(k==2 || k==3 ? 3:2) || hi>P+1 || lo>hi || wt<3 || wt>P) die("arguments");
    init();
    for(r=lo;r<=hi;r++) one_case(k);
    return 0;
}
