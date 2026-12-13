/* Exhaustive checks for n = odd * 2^k, odd <= 255,
 * 50000 < n <= 20000000. Each selected denominator is fully enumerated.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint64_t total(uint32_t n,uint32_t *d){uint64_t s=0;for(uint32_t m=1;m<=n;m++){d[m]=1+d[n%m];s+=d[m];}return s;}
int main(void){uint32_t cap=20000000,*d=calloc(2*(size_t)cap+1,sizeof(*d));if(!d)return 1;double best=-1e9;uint32_t arg=0;unsigned cases=0;for(uint32_t odd=1;odd<=255;odd+=2){for(uint32_t n=odd;n<=cap;n*=2){if(n>50000){uint64_t s=total(n,d),s2=total(2*n,d);int64_t gap=((int64_t)s2-(int64_t)(2*s+n-1))/2;double z=(double)gap/n;cases++;if(z>best){best=z;arg=n;printf("best n=%u odd=%u D=%lld D/n=%.12f\n",n,odd,(long long)gap,z);fflush(stdout);}if(gap>0){free(d);return 3;}}}}printf("passed %u cases best %u %.12f\n",cases,arg,best);free(d);}
