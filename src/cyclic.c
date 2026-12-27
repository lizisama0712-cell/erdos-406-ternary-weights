/* 循环折叠的计数检验。使用支持 128 位整数的 C17 编译器。
   入口依次取预算、低位剩余类起点、终点（不含）、原方案开关（可选）。 */
#ifdef SHORT_HEADERS
extern int printf(const char *, ...);
extern int fflush(void *);
extern int atoi(const char *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned long long u64;
__extension__ typedef unsigned __int128 u128;
__extension__ typedef __int128 i128;

enum { BASE=19683, X18=387420489, H=1062882, MOD13=1594323,
       T72=1326780, T78=1195740, T54=1292760 };
#define A 70607251260ULL
#define B 1596218129234820ULL
#define C 2486907845347849560ULL
#define X27 7625597484987ULL
#define X36 150094635296999121ULL
#define X39 4052555153018976267ULL
#define X54 ((u128)X27*X27)
#define P72 282429005041ULL
#define P78 29277067ULL
#define P54 19927ULL
#define P108 150094634909578633ULL
#define N72 531442ULL
#define N78 ((X39+1)/P78)
#define N54 ((X27+1)/P54)
#define N108 (X18+1ULL)
#define L72 ((u128)(X36-1)*N72)
#define L78 ((u128)(X39-1)*N78)
#define L54 ((u128)(X27-1)*N54)
#define L108 ((X54-1)*N108)
#define L0 (L78/7333)

typedef struct {
    int prefix, weight, length;
    u128 word;
    int r6[6], r18[18], r36[36];
    int d6[6], d18[18], d36[36];
    u64 v36;
} Anchor;
typedef struct { int v[6]; u128 word; } Extra;
static int budget, baseline;
static unsigned char sums[BASE];
static u128 tab72[T72],tab78[T78],tab54[T54];
static u64 rem73[2444], rem78[375180], rem54[9963];
static u64 inverse72, inverse78, inverse54, inverse108, inverse73;
static u64 beta72,beta78,beta54,beta108,betaD;
static u64 hits13, hits72, tries78, hits78, pair78, tries54, hits54, joint54;
static u64 tries108,hits108,pass108;
static int minimum=500;

static void check(int ok, const char *msg) {
    if(!ok) {
        printf("ERROR %s\n",msg);
        exit(2);
    }
}
static u64 powmod(u64 n,u64 p) {
    u64 result=1,y=2;
    while(n) {
        if(n&1) result=(u64)((u128)result*y%p);
        y=(u64)((u128)y*y%p);
        n>>=1;
    }
    return result;
}
static u64 inverse(u128 a,u64 p) {
    i128 x=1,y=0;
    u64 b=(u64)(a%p), c=p;
    while(c) {
        i128 t=x-(i128)(b/c)*y;
        x=y; y=t;
        u64 r=b%c;
        b=c; c=r;
    }
    check(b==1,"inverse");
    return (u64)((x+(i128)p)%p);
}
/* 即使 n 的代表小于 8，表中也只存非暂态的值。 */
static void raw(u128 *tab,int period,u128 m) {
    u128 v=256;
    for(int t=8;t<period+8;t++) {
        tab[t%period]=v;
        v+=v;
        if(v>=m) v-=m;
    }
    check(v==256,"short period");
}
static void small(u64 *a,int period,u64 p) {
    u64 v=1;
    for(int i=0;i<period;i++) {
        a[i]=v;
        v=v*2%p;
    }
    check(v==1,"odd period");
}
static void init(void) {
    for(int i=1;i<BASE;i++) sums[i]=(unsigned char)(sums[i/3]+i%3);
    inverse72=inverse(L72,P72);
    inverse78=inverse(L78,P78);
    inverse54=inverse(L54,P54);
    inverse108=inverse(L108,P108);
    inverse73=inverse(L0,7333);
    beta72=powmod(A/73,P72);
    beta78=powmod(A*47,P78);
    beta54=powmod(B*38,P54);
    beta108=powmod(C,P108);
    raw(tab72,T72,L72);
    raw(tab78,T78,L0);
    raw(tab54,T54,L54);
    small(rem73,2444,7333);
    small(rem78,375180,P78);
    small(rem54,9963,P54);
    check(A==H*66430ULL && B==22607*A && C==1558*B,"period ratios");
    check((A/73)%T72==0 && (A*47)%T78==0 && (A*47)%2444==0 &&
          (B*38)%T54==0,"outer periods");
    check(powmod(A,P72)==1 && B%375180==0 && C%9963==0,"main periods");
    betaD=1;
    for(int i=0;i<729;i++) betaD=(u64)((u128)betaD*beta108%P108);
    u64 x=1;
    for(int i=0;i<757;i++) x=(u64)((u128)x*betaD%P108);
    check(x==1,"final period");
    check(P72*N72==X36+1 && P78*N78==X39+1 && P54*N54==X27+1 &&
          (u128)P108*N108==X54+1 && L0*7333==L78,"splits");
}
static inline int s27(u64 x) {
    return sums[x%BASE]+sums[x/BASE%BASE]+sums[x/X18];
}
static inline int s36(u64 x) {
    return s27(x%X27)+sums[x/X27];
}
static inline int s39(u64 x) {
    return s36(x%X36)+sums[x/X36];
}
#if !defined(CYFAST) || defined(CYPROBE)
static inline int s54(u128 x) {
    return s27((u64)(x%X27))+s27((u64)(x/X27));
}
#endif
static inline u128 pos(u128 z,u64 b,u128 l) {
    return z>b?z-b:z+l-b;
}
static inline u64 crt(u64 v,u128 base,u64 inv,u64 prime) {
    u64 z=v+prime-(u64)(base%prime);
    return (u64)((u128)z*inv%prime);
}
/* 从两个半字生成普通数字，计算其在长度为 d 的圆周上的总进位。 */
static void unpack(int *digits,u64 x,int n) {
    for(int i=0;i<n;i++) {
        digits[i]=(int)(x%3);
        x/=3;
    }
    check(x==0,"word width");
}
static void carry(int *out,const int *digits,int k,int d,const int *target) {
    int fold[36]={0};
    for(int i=0;i<k;i++) fold[i%d]+=digits[i];
    int c=0;
    /* 第一遍从零计算，第二遍补齐循环回绕。 */
    for(int step=0;step<3;step++) {
        int start=c;
        for(int j=0;j<d;j++) {
            int t=c+fold[j];
            out[j]=t/3;
            if(step==2) check(t%3==target[j],"carry trit");
            c=out[j];
        }
        if(step==2) check(start==c,"cyclic carry");
    }
}
static void anchor(Anchor *a,int prefix,int s,int len,u64 x,u64 y) {
    int digits[72];
    unpack(digits,x,36); unpack(digits+36,y,36);
    a->word=x+(u128)y*X36;
    a->prefix=prefix; a->weight=s; a->length=len;
    a->v36=1+(x+y-1)%(X36-1);
    unpack(a->r36,a->v36,36);
    unpack(a->r18,1+(a->v36-1)%(X18-1),18);
    unpack(a->r6,1+(a->v36-1)%728,6);
    carry(a->d36,digits,72,36,a->r36);
    carry(a->d18,digits,72,18,a->r18);
    carry(a->d6,digits,72,6,a->r6);
}
static inline int maximum(int x,int y) {return x>y?x:y;}
static int join78(Extra *q,const Anchor *a,u64 x,u64 y) {
    int digits[78],v[6],s=0;
    q->word=x+(u128)y*X39;
    unpack(digits,x,39); unpack(digits+39,y,39);
    carry(v,digits,78,6,a->r6);
    for(int j=0;j<6;j++) {
        q->v[j]=maximum(v[j]-a->d6[j],0);
        s+=q->v[j];
    }
    return a->weight+2*s;
}
static int join54(const Extra *q,const Anchor *a,u64 x,u64 y) {
    int digits[54],v[18],s=0;
    unpack(digits,x,27); unpack(digits+27,y,27);
    carry(v,digits,54,18,a->r18);
    int separate=0;
    for(int j=0;j<6;j++) {
        int cost=0,raw=0;
        for(int l=j;l<18;l+=6) {
            cost+=maximum(v[l]-a->d18[l],0);
            raw+=v[l]-a->d18[l];
        }
        separate+=cost;
        s+=maximum(baseline?raw:cost,q->v[j]);
    }
    if(baseline) s=maximum(s,separate);
    return a->weight+2*s;
}
static int join108(const Extra *q,const Anchor *a,u128 x,u128 y) {
    int digits[108],v[36],s=0;
    unpack(digits,(u64)(x%X27),27); unpack(digits+27,(u64)(x/X27),27);
    unpack(digits+54,(u64)(y%X27),27); unpack(digits+81,(u64)(y/X27),27);
    carry(v,digits,108,36,a->r36);
    for(int j=0;j<6;j++) {
        int cost=0;
        for(int l=j;l<36;l+=6) cost+=maximum(v[l]-a->d36[l],0);
        s+=maximum(cost,q->v[j]);
    }
    return a->weight+2*s;
}
#ifdef CYFAST
/* 固定乘数的整除近似。q≤floor(a*b/p)≤q+1，余差至多 2p-1。 */
typedef struct {u64 b, ratio;} Factor;
static Factor factors[757];

static inline Factor precalc(u64 b,u64 p) {
    return (Factor){b,(u64)(((u128)b<<64)/p)};
}
static inline u64 muladd(u64 a,Factor f,u64 t,u64 p) {
    u64 q=(u64)(((u128)a*f.ratio)>>64);
    u64 r=a*f.b+t-q*p;
    if(r>=2*p) r-=2*p;
    if(r>=p) r-=p;
    return r;
}
/* 原数不超过 3^54-1。先丢弃 22 个低位，商估值向下误差小于 1。 */
static inline u64 limb(u128 value) {
    const u64 mu=(u64)(((u128)1<<86)/X27);
    u64 q=(u64)((u128)(u64)(value>>22)*mu>>64);
    return q+((u64)value-q*X27>=X27);
}
static inline int quicksum(u128 value) {
    u64 q=limb(value);
    return s27(q)+s27((u64)value-q*X27);
}
static void fastinit(void) {
    u64 b=1;
    for(int i=0;i<757;i++) {
        factors[i]=precalc(b,P108);
        b=(u64)((u128)b*betaD%P108);
    }
    check(b==1,"factor period");
}
#ifdef CYSCREEN
/* 只看 54 位减法中最低的 18 位。将入借位暂置 0，所得进位数是下界。 */
static inline int sum18(unsigned x) {
    return sums[x%BASE]+sums[x/BASE];
}
static inline int bottomcost(unsigned low,u64 c,unsigned r) {
    unsigned x=low+X18-(unsigned)(c%X18);
    x-=x>=X18?X18:0;
    unsigned y=r+(x>r?X18:0)-x;
    return sum18(x)+sum18(y)-(int)(x>r);
}
#endif
static void test108(const Anchor *a,const Extra *q,u64 n,int lift,u128 v54,u64 value) {
    u64 residue=1+(u64)((v54-1)%(X36-1));
    u64 adjust=(a->v36+(X36-1)-residue)%(X36-1);
    check(adjust%(X18-1)==0,"CRT 54/36");
    u128 u=v54+(u128)(adjust/(X18-1))*(X54-1);
    u64 ab=(u64)((u128)value*inverse108%P108);
    u64 bias=(P108-(u64)((u+a->prefix)%P108*inverse108%P108))%P108;
    u128 bottom=u%X54, top=u/X54;
    tries108+=757;
#ifdef CYSCREEN
    unsigned r=(unsigned)(v54%X18),low=(unsigned)(bottom%X18);
    int fixedpart=a->length+quicksum(v54)-sum18(r);
#endif
    int best=minimum;
    for(int i=0;i<757;i++) {
        u64 c=muladd(ab,factors[i],bias,P108);
#ifdef CYSCREEN
        int lower=fixedpart+bottomcost(low,c,r);
        if(lower>budget && lower>=best) continue;
#endif
        u128 diff=(u128)c*N108;
        int borrow=bottom<diff;
        u128 x=bottom+borrow*X54-diff;
        u128 y=top+diff-borrow;
        int s=a->length+quicksum(x)+quicksum(y);
        if(s<best) best=s;
        if(s<=budget) {
            hits108++;
            int price=a->length+join108(q,a,x,y);
#ifdef CYDETAIL
            printf("single %llu %d %d %d %d\n",n,lift,i,s,price);
#endif
            if(baseline || price<=budget) {
                if(pass108<10000)
                    printf("remaining %llu %d %d %d %d\n",n,lift,i,s,price);
                pass108++;
            }
        }
    }
    minimum=best;
}
#else
static void test108(const Anchor *a,const Extra *q,u64 n,int lift,u128 v54,u64 value) {
    /* L108 为 (3^54-1)(3^18+1)，其正余数由 54 与 36 确定。 */
    u64 residue=1+(u64)((v54-1)%(X36-1));
    u64 adjust=(a->v36+(X36-1)-residue)%(X36-1);
    check(adjust%(X18-1)==0,"CRT 54/36");
    u128 u=v54+(u128)(adjust/(X18-1))*(X54-1);
    u64 c=crt(value,u+a->prefix,inverse108,P108);
    u64 bias=(u64)(((u+a->prefix)%P108)*(betaD-1)%P108*inverse108%P108);
    u128 bottom=u%X54, top=u/X54;
    tries108+=757;
    for(int i=0;i<757;i++) {
        u128 diff=(u128)c*N108;
        int borrow=bottom<diff;
        u128 x=bottom+borrow*X54-diff;
        u128 y=top+diff-borrow;
        int s=a->length+s54(x)+s54(y);
        if(s<minimum) minimum=s;
        if(s<=budget) {
            hits108++;
            int price=a->length+join108(q,a,x,y);
#ifdef CYDETAIL
            printf("single %llu %d %d %d %d\n",n,lift,i,s,price);
#endif
            if(baseline || price<=budget) {
                if(pass108<10000)
                    printf("remaining %llu %d %d %d %d\n",n,lift,i,s,price);
                pass108++;
            }
        }
        c=(u64)(((u128)c*betaD+bias)%P108);
    }
}

#endif

static u64 total19, indiv19, joined19;
static int lifts[64], back729[729], liftBeta[729];
static u64 ratio108[729];
#define MOD19 1162261467ULL

static void lowinit(void) {
    int count=0;
    for(int i=0;i<729;i++) {
        int t=i;
        while(t && t%3!=2) t/=3;
        if(!t) lifts[count++]=i;
        if(i%3) back729[i]=(int)inverse(i,729);
        ratio108[i]=i?(u64)((u128)ratio108[i-1]*beta108%P108):1;
        liftBeta[i]=sums[i];
    }
    check(count==64 && powmod(C,MOD19)==1+668ULL*MOD13,"low lifts");
    check(powmod(H,MOD13)==1,"low period");
}
static void test19(const Anchor *a,const Extra *q,u64 n,u128 v54,u64 v108) {
    u64 z=powmod(n,MOD19);
    check(z%MOD13==(u64)a->prefix,"inconsistent 13");
    int first=(int)(z/MOD13),inv=back729[(a->prefix%729)*668%729];
    total19+=64;
    for(int u=0;u<64;u++) {
        int d=lifts[u], delta=d*MOD13;
        int sz=a->length+liftBeta[d];
        u128 w=pos(a->word,(u64)delta,(u128)X36*X36-1);
        u64 w0=(u64)(w%X36),w1=(u64)(w/X36);
        int sw=s36(w0)+s36(w1);
        if(sw+sz>budget) continue;
        u128 g=pos(q->word,(u64)delta,(u128)X39*X39-1);
        u64 g0=(u64)(g%X39),g1=(u64)(g/X39);
        if(s39(g0)+s39(g1)+sz>budget) continue;
        u128 v=pos(v54,(u64)delta,X54-1);
        u64 x=(u64)(v%X27),y=(u64)(v/X27);
        if(s27(x)+s27(y)+sz>budget) continue;
        indiv19++;
        Anchor h;
        Extra ex;
        anchor(&h,a->prefix+delta,sw,sz,w0,w1);
        if(join78(&ex,&h,g0,g1)+sz>budget) continue;
        if(join54(&ex,&h,x,y)+sz>budget) continue;
        joined19++;
        int j=(d+729-first)*inv%729;
        u64 value=(u64)((u128)v108*ratio108[j]%P108);
        test108(&h,&ex,n,j,v,value);
    }
}
static void test54(const Anchor *a,const Extra *q,u64 n) {
    u64 start=0;
    int initialized=0;
    tries54+=1558;
    for(int i=0;i<38;i++) {
        u64 n0=n+i*B;
        u128 u=pos(tab54[n0%T54],a->prefix,L54);
        u64 c=crt(rem54[n0%9963],u+a->prefix,inverse54,P54);
        u64 low=(u64)(u%X27),high=(u64)(u/X27);
        u64 bias=(u64)((u+a->prefix)%P54)*(beta54-1)%P54*inverse54%P54;
        for(int j=0;j<41;j++) {
            u64 diff=c*N54;
            int borrow=low<diff;
            u64 x=low+borrow*X27-diff, y=high+diff-borrow;
            int s=s27(x)+s27(y);
            if(s+a->length<=budget) {
                hits54++;
                if(join54(q,a,x,y)+a->length<=budget) {
                    joint54++;
                    if(!initialized) {start=powmod(n,P108); initialized=1;}
                    int digit=i+38*j;
                    u64 power=(u64)((u128)start*powmod(B*digit,P108)%P108);
                    test19(a,q,n+digit*B,x+(u128)y*X27,power);
                }
            }
            c=(c*beta54+bias)%P54;
        }
    }
}
static void test78(const Anchor *a,u64 n) {
    tries78+=22607;
    for(int i=0;i<47;i++) {
        u64 n0=n+i*A;
        u128 z=tab78[n0%T78];
        z+=L0*crt(rem73[n0%2444],z,inverse73,7333);
        u128 u=pos(z,a->prefix,L78);
        u64 c=crt(rem78[n0%375180],u+a->prefix,inverse78,P78);
        u64 low=(u64)(u%X39),high=(u64)(u/X39);
        u64 bias=(u64)((u+a->prefix)%P78)*(beta78-1)%P78*inverse78%P78;
        for(int j=0;j<481;j++) {
            u64 diff=c*N78;
            int borrow=low<diff;
            u64 x=low+borrow*X39-diff, y=high+diff-borrow;
            int s=s39(x)+s39(y);
            if(s+a->length<=budget) {
                hits78++;
                Extra q;
                if(join78(&q,a,x,y)+a->length<=budget) {
                    pair78++;
                    test54(a,&q,n0+j*47*A);
                }
            }
            c=(c*beta78+bias)%P78;
        }
    }
}
static void test72(u64 n,int b,int s) {
    for(int i=0;i<910;i++) {
        u64 n0=n+i*(u64)H;
        u128 u=pos(tab72[n0%T72],b,L72);
        u64 c=crt(powmod(n0,P72),u+b,inverse72,P72);
        u64 low=(u64)(u%X36),high=(u64)(u/X36);
        u64 bias=(u64)(((u+b)%P72)*(beta72-1)%P72*inverse72%P72);
        for(int j=0;j<73;j++) {
            u64 diff=c*N72;
            int borrow=low<diff;
            u64 x=low+borrow*X36-diff, y=high+diff-borrow;
            int cost=s36(x)+s36(y);
            if(cost+s<=budget) {
                hits72++;
                Anchor a;
                anchor(&a,b,cost,s,x,y);
                test78(&a,n0+j*(A/73));
            }
            c=(u64)(((u128)c*beta72+bias)%P72);
        }
    }
}
static void summary(int final) {
    printf("%s %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %d\n",
           final?"total":"progress",budget,hits13,hits72,tries78,hits78,pair78,
           tries54,hits54,joint54,tries108,hits108,pass108,minimum);
    fflush(0);
}
int main(int argc,char **argv) {
    if(argc!=4 && argc!=5) {
        printf("Usage: cyclic budget begin end [baseline]\n");
        return 1;
    }
    budget=atoi(argv[1]);
    int begin=atoi(argv[2]),end=atoi(argv[3]);
    check(0<=begin && begin<end && end<=H && budget>=48 && budget<=66,"arguments");
    baseline=argc==5 && atoi(argv[4])==1;
    init();
    lowinit();
#ifdef CYFAST
    fastinit();
#endif
    int z=1;
    for(int i=0;i<end;i++) {
        if(i>=begin) {
            int t=z,s=0;
            while(t && t%3<2) {s+=t%3; t/=3;}
            if(!t) {
                hits13++;
                test72(i,z,s);
                if(hits13%256==0) summary(0);
            }
        }
        z=z*2%MOD13;
    }
    check((u128)joined19*757==tries108 && (u128)joint54*64==total19, "counter width");
    summary(1);
    printf("low19 %llu %llu %llu\n",total19,indiv19,joined19);
    return 0;
}
