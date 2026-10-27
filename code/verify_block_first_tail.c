#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
int main(void) {
  const uint64_t n=UINT64_C(1)<<28;
  uint64_t odd=0, tails=0;
  for(uint64_t mu=1;mu<n;mu+=2) {
    uint64_t q=n/mu, r=n%mu;
    if(q&1) {++odd; if(r>1) ++tails;}
  }
  printf("odd_first_quotients=%" PRIu64 " blocks_longer_than_one=%" PRIu64 "\n",odd,tails);
  return odd!=UINT64_C(93032849) || tails!=UINT64_C(93032786);
}
