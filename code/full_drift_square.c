#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include <errno.h>
/* Exact full-grid and odd-input moments. Default peak memory: 256 MiB.
   The elementary bound length <= 2 sqrt(n)+1 keeps totals within int64_t. */
int main(int argc, char **argv) {
 unsigned cap=25;
 if (argc>2) return 2;
 if (argc==2) {
  char *end;
  errno=0;
  unsigned long parsed=strtoul(argv[1],&end,10);
  if(errno || !*argv[1] || *end || parsed<1 || parsed>27) return 2;
  cap=(unsigned)parsed;
 }
 puts("k,law,count,length_sum,drift_sum,drift_square_sum,square_minus_twice_steps");
 for (unsigned k=1;k<=cap;k++) {
  uint32_t n=1u<<k;
  int32_t *d=calloc((size_t)n+1,sizeof(*d));
  uint32_t *l=calloc((size_t)n+1,sizeof(*l));
  if(!d || !l) { free(d); free(l); return 1; }
  int64_t ds[2]={0,0}, dss[2]={0,0};
  uint64_t ls[2]={0,0};
  for(uint32_t b=1;b<=n;b++) {
   uint32_t r=n%b, q=n/b;
   l[b]=1+l[r];
   d[b]=r?1-__builtin_ctz(q)+d[r]:0;
   for(unsigned j=0;j<2;j++) if(!j || (b&1)) {
    ds[j]+=d[b]; dss[j]+=(int64_t)d[b]*d[b]; ls[j]+=l[b];
   }
  }
  for(unsigned j=0;j<2;j++) {
   uint64_t count=n>>j;
   int64_t gap=dss[j]-2*(int64_t)(ls[j]-count);
   printf("%u,%s,%"PRIu64",%"PRIu64",%"PRId64",%"PRId64",%"PRId64"\n",k,j?"odd":"full",count,ls[j],ds[j],dss[j],gap);
  }
  fflush(stdout); free(d); free(l);
 }
 return 0;
}
