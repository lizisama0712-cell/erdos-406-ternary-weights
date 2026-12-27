/* 单个指数的逐层核对，包含主程序的实现，另行编译本文件。 */
#define CYPROBE
#define main cyclic_main
#include "cyclic.c"
#undef main

static void print_pair(u128 x) {
    printf(" %llu %llu",(u64)(x>>64),(u64)x);
}
static u64 random_word(void) {
    static u64 state=406;
    state=state*6364136223846793005ULL+1442695040888963407ULL;
    return state;
}
static u128 upper108;
static u128 test_case(int k,u64 n,u64 b,u128 prev,u64 value,u64 choice) {
    u64 prime,inv,beta,n0,z,no,t;
    u128 m,u;
    if(k==72) {
        n%=A;
        t=A/73; n0=n%t;
        m=L72; prime=P72; inv=inverse72; beta=beta72;
        z=powmod(n0,P72);
        u=pos(tab72[n0%T72],b,m);
        no=n/t;
    } else if(k==78) {
        n%=B;
        t=A*47; n0=n%t;
        m=L78; prime=P78; inv=inverse78; beta=beta78;
        z=rem78[n0%375180];
        u=tab78[n0%T78];
        u+=L0*crt(rem73[n0%2444],u,inverse73,7333);
        u=pos(u,b,m);
        no=n/t;
    } else if(k==54) {
        t=B*38; n0=n%t;
        m=L54; prime=P54; inv=inverse54; beta=beta54;
        z=rem54[n0%9963];
        u=pos(tab54[n0%T54],b,m);
        no=n/t;
    } else {
        m=L108; prime=P108; inv=inverse108; beta=betaD;
        z=value;
        u=prev;
        no=choice;
    }
    u64 c=crt(z,u+b,inv,prime);
    u64 bias=(u64)((u+b)%prime*(beta-1)%prime*inv%prime);
    for(u64 l=0;l<no;l++) c=(u64)(((u128)c*beta+bias)%prime);
#ifdef CYFAST
    if(k==108) {
        u64 ab=(u64)((u128)value*inverse108%P108);
        u64 add=(P108-(u64)((u+b)%P108*inverse108%P108))%P108;
        check(muladd(ab,factors[choice],add,P108)==c,"fixed product");
    }
#endif
    u128 X=k==72?(u128)X36:k==78?(u128)X39:k==54?(u128)X27:X54;
    u128 diff=(u128)c*(m/(X-1));
    int borrow=u%X<diff;
    u128 x=u%X+borrow*X-diff,y=u/X+diff-borrow;
    check(x<X && y<X,"half width");
    if(k==108) {upper108=y; return x;}
    check(x+y*X==u+c*m,"half split");
    return u+c*m;
}

int main(void) {
    init(); lowinit();
#ifdef CYFAST
    fastinit();
    u128 edges[]={0,1,X27-1,X27,X27+1,X54-X27-1,X54-X27,X54-1};
    for(unsigned i=0;i<sizeof(edges)/sizeof(*edges);i++) {
        check(quicksum(edges[i])==s54(edges[i]),"edges");
    }
#endif
    for(int t=0;t<2048;t++) {
        u64 n=random_word()%C,j=random_word()%729,i=random_word()%757;
        if(t<32) {n=(unsigned)t; j=i=0;}
        if(t==32) {n=C-1; j=728; i=756;}
        u64 b=powmod(n,MOD13);
        u64 d=(powmod(n,MOD19)/MOD13+(b%729)*668*j)%729;
        int inv=back729[(b%729)*668%729];
        check((d+729-powmod(n,MOD19)/MOD13)*inv%729==j,"lift");
        u64 value=(u64)((u128)powmod(n,P108)*ratio108[j]%P108);
        u128 ra=test_case(72,n,b,0,0,0);
        u128 rb=test_case(78,n,b,0,0,0);
        u128 rc=test_case(54,n,b,0,0,0);
        printf("%llu %llu %llu",n,j,i);
        if(t%2) {
            b+=d*MOD13;
            ra=pos(ra,d*MOD13,(u128)X36*X36-1);
            rb=pos(rb,d*MOD13,(u128)X39*X39-1);
            rc=pos(rc,d*MOD13,X54-1);
        }
        printf(" %d %llu",t%2?19:13,b);
        Anchor a;
        Extra q;
        u64 x=(u64)(ra%X36),y=(u64)(ra/X36);
        anchor(&a,(int)b,s36(x)+s36(y),s27(b),x,y);
        int s=join78(&q,&a,(u64)(rb%X39),(u64)(rb/X39));
        int t54=join54(&q,&a,(u64)(rc%X27),(u64)(rc/X27));
        baseline=1;
        int separate=join54(&q,&a,(u64)(rc%X27),(u64)(rc/X27));
        baseline=0;
        u64 adjust=(a.v36+(X36-1)-(1+(u64)((rc-1)%(X36-1))))%(X36-1);
        check(adjust%(X18-1)==0,"intersection");
        u128 u=rc+(u128)(adjust/(X18-1))*(X54-1);
        u128 z=test_case(108,n,b,u,value,i);
        int t108=join108(&q,&a,z,upper108);
        print_pair(ra); print_pair(rb); print_pair(rc);
        print_pair(z); print_pair(upper108);
        int last=s54(z)+s54(upper108);
#ifdef CYFAST
        check(last==quicksum(z)+quicksum(upper108),"sums");
#ifdef CYSCREEN
        u64 c=crt(value,u+b,inverse108,P108);
        u64 bias=(u64)((u+b)%P108*(betaD-1)%P108*inverse108%P108);
        for(u64 phase=0;phase<i;phase++) c=(u64)(((u128)c*betaD+bias)%P108);
        unsigned low=(unsigned)(u%X18), r=(unsigned)(rc%X18);
        int lower=quicksum(rc)-sum18(r)+bottomcost(low,c,r);
        check(lower<=last && (last-lower)%2==0,"screen");
#endif
#endif
        printf(" %d %d %d %d %d %d\n",a.weight,s,separate,t54,last,t108);
    }
    return 0;
}
