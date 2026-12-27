/* 五位分块验证器。输入常量由 factors.py 用 Python 大整数算出。
   用法见 README。每个进程处理一个乘数与一个中心的一组赋值。 */
#ifdef SHORT_HEADERS
extern int printf(const char *, ...);
extern int fflush(void *);
extern int atoi(const char *);
extern void exit(int);
extern void *fopen(const char *, const char *);
extern unsigned long long fread(void *, unsigned long long, unsigned long long, void *);
extern int fclose(void *);
typedef void Stream;
#else
#include <stdio.h>
#include <stdlib.h>
typedef FILE Stream;
#endif
typedef unsigned long long U;
typedef long long S;
typedef __int128 Wide;
typedef unsigned char Byte;

enum { W=5, Q=243, R=121, WORDS=85, PREC=200, SEG=7, NC=32, SM=59049 };
#define FACTOR 205891132094649LL
typedef struct { Byte z[WORDS]; } Big;
typedef struct { short d, q; Byte cost; } Choice;
static Big a0[5], small[PREC+2][2], g[WORDS][Q];
static Choice choices[Q][NC];
static Byte weights[SM], admissible[Q], nopts[Q][W+1];
static int s0=-1, rad[W+1], mid[W+1], start, length, furthest, rootlen;
static int radexp, sign, a, r, budget;
static Wide mod, half, change[W+1][PREC/W+2][Q];
static U visited, accepted, cut, zero;
static int reference[WORDS];
static Big y[WORDS];
static unsigned carry[WORDS], known[WORDS];

/* 失败时退出整个案例，驱动程序不接受截断的输出。 */
static void stop(const char *message) {
    printf("ERROR %s at k=%d sign=%d center=%d r=%d\n",message,radexp,sign,a,r);
    exit(2);
}
static Big read_big(Stream *input) {
    Big x;
    if(fread(&x,1,sizeof x,input)!=sizeof x) stop("missing constants");
    for(int j=0;j<WORDS;j++) if(x.z[j]>=Q) stop("bad constant digit");
    return x;
}
static void load(const char *name) {
    Stream *fp=fopen(name,"rb");
    if(!fp) stop("cannot open constants");
    for(int j=0;j<5;j++) a0[j]=read_big(fp);
    for(int j=0;j<PREC+2;j++) for(int u=0;u<2;u++) small[j][u]=read_big(fp);
    for(int h=1;h<WORDS;h++) {
        g[h][R].z[0]=1;
        for(int u=1;u>=-1;u-=2) for(int d=1;d<=R;d++) {
            Big x=read_big(fp);
            if(x.z[0]!=1) stop("constant term");
            for(int j=1;j<h;j++) if(x.z[j]!=0) stop("factor order");
            if(x.z[h]%3!=(u==1?2:1)*(d%3)%3) stop("leading digit");
            g[h][R+u*d]=x;
        }
    }
    Byte extra=0;
    if(fread(&extra,1,1,fp)) stop("trailing constants");
    fclose(fp);
}
static Wide center(Wide x) {
    if(x>half) x-=mod;
    if(x< -half) x+=mod;
    return x;
}
static void tables(void) {
    rad[0]=1;
    for(int j=1;j<=W;j++) { rad[j]=3*rad[j-1]; mid[j]=rad[j]/2; }
    for(int i=0;i<SM;i++) {
        int x=i;
        while(x) { weights[i]+=(x%3!=0); x=(x+1)/3; }
    }
    for(int i=0;i<Q;i++) {
        int clean=1;
        for(int x=i;x;x/=3) if(x%3==2) clean=0;
        admissible[i]=(Byte)clean;
    }
    if((U)Q*Q*Q*Q*Q*Q!=FACTOR) stop("radix");
    mod=1;
    for(int i=0;i<radexp;i++) mod*=3;
    mod-=sign;
    half=mod/2;
    for(int f=1;f<=W;f++) {
        Wide p=1%mod;
        for(int i=0;i<f;i++) p=center(p*3);
        for(int b=0;b<PREC/W+2;b++) {
            Wide x=0;
            for(int i=1;i<=R;i++) {
                x=center(x+p);
                change[f][b][R+i]=x;
                change[f][b][R-i]=-x;
            }
            for(int i=0;i<W;i++) p=center(p*3);
        }
    }
}
/* 最小高位代价。取绝对值后以十位为一组求平衡权重。 */
static inline int fits(Wide c, int left) {
    if(c<0) c=-c;
    if(c<SM) return weights[(unsigned)c]<=left;
    if(left<=0) return 0;
    while(c>=(Wide)0x7FFFFFFFFFFFFFFFULL) {
        int x=(int)(c%SM);
        int neg=x>SM/2;
        left-=weights[neg?SM-x:x];
        if(left<0) return 0;
        c=c/SM+neg;
    }
    U v=(U)c;
    while(v>=SM) {
        int x=v%SM, neg=x>SM/2;
        left-=weights[neg?SM-x:x];
        if(left<0) return 0;
        v=v/SM+neg;
    }
    return weights[v]<=left;
}
static inline int lowcost(int d) { return weights[d<0?-d:d]; }

/* 从 32 种合法的输出块反解输入。 */
static void invert(int slope) {
    if(slope==s0) return;
    s0=slope;
    int inv=1;
    while(inv<Q && inv*slope%Q!=1) inv++;
    if(inv==Q) stop("nonunit");
    int bs[NC], n=0;
    for(int i=0;i<Q;i++) if(admissible[i]) bs[n++]=i;
    if(n!=NC) stop("block size");
    for(int z=0;z<Q;z++) {
        int pos=0, d[NC];
        for(int j=0;j<NC;j++) d[j]=((bs[j]-z)*inv+Q*Q+R)%Q-R;
        for(int b=0;b<=W;b++) {
            for(int j=0;j<NC;j++) if(lowcost(d[j])==b) {
                int adj=(z+d[j]*slope+Q*Q)/Q-Q;
                choices[z][pos++]=(Choice){(short)d[j],(short)adj,(Byte)b};
            }
            nopts[z][b]=(Byte)pos;
        }
        if(pos!=NC) stop("count");
    }
}
static void times(Big *x, const Big *m) {
    unsigned acc[WORDS]={0};
    for(int i=0;i<length;i++) if(m->z[i]) {
        for(int j=0;j<length-i;j++) acc[i+j]+=(unsigned)x->z[j]*m->z[i];
    }
    for(int i=0;i<length;i++) {
        x->z[i]=acc[i]%Q;
        if(i+1<length) acc[i+1]+=acc[i]/Q;
    }
}

/* 直接乘入已生成的完整幂。只展开当前分支所需的列。 */
static void exact(int h, int target) {
    int i=(int)known[h];
    if(i>=target) return;
    if(h<=start || target>length) stop("column");
    exact(h-1,target);
    const Byte *prev=y[h-1].z, *m=g[h-1][reference[h-1]+R].z;
    Byte *out=y[h].z;
    if(!i) {
        for(i=0;i<h-1;i++) out[i]=prev[i];
        carry[h]=0;
    }
    unsigned c=carry[h];
    for(;i<target;i++) {
        c+=prev[i];
        for(int j=h-1;j<=i;j++) c+=(unsigned)prev[i-j]*m[j];
        out[i]=c%Q;
        c/=Q;
    }
    known[h]=target;
    carry[h]=c;
}
static void explore(int h, int w, Wide residue);
static void descend(int anchor, int h, int end, int w, Wide residue, U z, S slope) {
    visited++;
    if(h>furthest) furthest=h;
    int lo=z%Q;
    int n=nopts[lo][w<W?w:W];
    S offset=(S)(z/Q)+(R+1)*FACTOR;
    for(int i=0;i<n;i++) {
        Choice op=choices[lo][i];
        int b=w-op.cost;
        Wide c=residue;
        if(radexp) {
            c=center(c+change[rootlen][h-start][R+op.d]);
            if(!fits(c,b)) { cut++; continue; }
        }
        accepted++;
        U next=(U)(offset+slope*op.d+op.q);
        reference[h]=op.d;
        if(b && h+1<end) {
            descend(anchor,h+1,end,b,c,next,slope);
            continue;
        }
        if(!b) {
            zero++;
            int j=h+1;
            while(j<end && admissible[next%Q]) { next/=Q; j++; }
            if(j>furthest) furthest=j;
            if(j<end) continue;
            for(int i=h+1;i<end;i++) reference[i]=0;
        }
        for(int j=anchor+1;j<=end;j++) known[j]=0;
        explore(end,b,c);
    }
}
static void explore(int h, int w, Wide residue) {
    if(h>furthest) furthest=h;
    if(h>=length) stop("unresolved branch");
    if(w==0) {
        int j=h;
        while(j<length) {
            exact(h,j+1);
            if(!admissible[y[h].z[j]]) break;
            j++;
        }
        if(j>furthest) furthest=j;
        if(j==length) stop("unresolved tail");
        return;
    }
    int span=1;
    if(w<=5 && h>=SEG) span=SEG;
    if(span+h>length) span=length-h;
    exact(h,h+span);
    U slope=0, z=0;
    const Byte *x=y[h].z, *u=g[h][R+1].z+h;
    for(int j=span-1;j>=0;j--) z=z*Q+x[h+j];
    /* 由低到高进位，避免完整卷积溢出。 */
    U place=1;
    unsigned acc=0;
    for(int i=0;i<span;i++) {
        for(int j=0;j<=i;j++) acc+=(unsigned)x[j]*u[i-j];
        slope+=place*(acc%Q);
        acc/=Q;
        place*=Q;
    }
    if((int)(slope%Q)!=s0) stop("unexpected slope");
    descend(h,h,h+span,w,residue,z,(S)(slope/Q));
}

static void run(int idx) {
    start=(r+1)/W+1;
    rootlen=start*W-r-1;
    length=start+(PREC-rootlen)/W;
    if(length>=WORDS) stop("too many words");
    furthest=start-1;
    visited=accepted=cut=zero=0;
    Big root[2]={a0[idx],a0[idx]};
    for(int x=1;x<=mid[rootlen];x++) {
        for(int t=0;t<2;t++) {
            times(&root[t],&small[r][t]);
            if(x%3==0) continue;
            Wide residue=(t?-x:x)%mod;
            residue=center(residue);
            int left=budget-lowcost(x);
            if(left<0 || !fits(residue,left)) continue;
            int j=0;
            while(j<start && admissible[root[t].z[j]]) j++;
            if(j<start) continue;
            y[start]=root[t];
            known[start]=length;
            invert((int)y[start].z[0]*g[start][R+1].z[start]%Q);
            explore(start,left,residue);
        }
    }
    int through=(furthest+1)*W-r-1;
    if(through<=0 || through>PREC) stop("bad depth");
    printf("%d,%d,%d,%d,%d,%d,%llu,%llu,%llu,%llu\n",
           budget,radexp,sign,a,r,through,visited,accepted,cut,zero);
    fflush(0);
}

int main(int argc, char **argv) {
    if(argc!=8) {
        printf("Usage: fold constants weight k sign center first_r last_r\n"); return 1;
    }
    budget=atoi(argv[2]);
    radexp=atoi(argv[3]);
    sign=atoi(argv[4]);
    a=atoi(argv[5]);
    int lo=atoi(argv[6]), hi=atoi(argv[7]);
    int centers[]={0,2,8,-1,-3};
    int idx=0;
    while(idx<5 && centers[idx]!=a) idx++;
    if(idx==5 || radexp<0 || radexp>78 || (radexp==0 ? sign!=0 : (sign!=1 && sign!=-1)) ||
       lo<(idx==2||idx==3?3:2) || hi>PREC+1 || lo>hi || budget<1 || budget>24) stop("arguments");
    load(argv[1]);
    tables();
    for(r=lo;r<=hi;r++) run(idx);
    return 0;
}
