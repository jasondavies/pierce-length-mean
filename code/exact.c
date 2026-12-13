/* Exact dynamic programming: f(b)=1+f(2^k mod b), f(0)=0.
 * Counts every numerator including b=2^k. No sampling.
 * Optional maximum exponent 31 uses about 8 GiB. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    unsigned end = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 10) : 24;
    if (end < 1 || end > 31) return 2;
    puts("k,n,total,odd_total,mean,odd_mean,max_length,argmax");
    for (unsigned k=1; k<=end; ++k) {
        uint32_t n=UINT32_C(1)<<k, max=0, arg=0;
        uint64_t total=0, odd=0;
        uint32_t *d=calloc((size_t)n+1,sizeof(*d));
        if (!d) return 1;
        for (uint32_t b=1;b<=n;++b) {
            uint32_t v=1+d[n%b]; d[b]=v; total+=v;
            if (b&1) odd+=v;
            if (v>max) {max=v;arg=b;}
        }
        printf("%u,%u,%llu,%llu,%.12f,%.12f,%u,%u\n",k,n,
          (unsigned long long)total,(unsigned long long)odd,
          (double)total/n,(double)odd/(n/2),max,arg);
        fflush(stdout); free(d);
    }
}
