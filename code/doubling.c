/* Exact finite checks of the conjecture H(n)<=S(n).
 * Each selected denominator is enumerated, even in the random-input mode.
 * Usage: doubling all MAX_N | doubling random MAX_N TRIALS SEED
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t total(unsigned n, unsigned *d) {
    uint64_t s=0;
    for (unsigned m=1;m<=n;m++) {d[m]=1+d[n%m];s+=d[m];}
    return s;
}
int main(int argc,char **argv) {
    if (argc<3) return 2;
    unsigned cap=(unsigned)strtoul(argv[2],NULL,10);
    if (!cap || cap>10000000) return 2;
    unsigned *d=calloc(2*(size_t)cap+1,sizeof(*d));
    if (!d) return 1;
    if (!strcmp(argv[1],"all")) {
        uint64_t *s=calloc(2*(size_t)cap+1,sizeof(*s));
        if (!s) {free(d);return 1;}
        for (unsigned n=1;n<=2*cap;n++) {
            s[n]=total(n,d);
            if (n%2==0 && s[n]>2*s[n/2]+n/2-1) {
                printf("Counterexample n=%u S(n)=%llu S(2n)=%llu\n",n/2,
                       (unsigned long long)s[n/2],(unsigned long long)s[n]);
                free(s);free(d);return 3;
            }
        }
        printf("Exact check passed for every 1<=n<=%u.\n",cap);
        free(s);
    } else if (!strcmp(argv[1],"random") && argc==5) {
        unsigned trials=(unsigned)strtoul(argv[3],NULL,10);
        uint32_t state=(uint32_t)strtoul(argv[4],NULL,10);
        if (!trials) {free(d);return 2;}
        for (unsigned t=0;t<trials;t++) {
            state=state*UINT32_C(1664525)+UINT32_C(1013904223);
            unsigned n=1+state%cap;
            uint64_t s=total(n,d),s2=total(2*n,d);
            if (s2>2*s+n-1) {
                printf("Counterexample n=%u S(n)=%llu S(2n)=%llu\n",n,
                       (unsigned long long)s,(unsigned long long)s2);
                free(d);return 3;
            }
        }
        printf("Exact check passed for %u pseudorandom n<=%u; initial seed %s.\n",
               trials,cap,argv[4]);
    } else {free(d);return 2;}
    free(d);return 0;
}
