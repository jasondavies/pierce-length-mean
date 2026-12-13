/* Paired Monte Carlo estimates of (H(2^k)-S(2^k))/2^k.
 * Fixed seed 20261028, one million uniform numerators per exponent, k=29..62.
 * SplitMix64 output is masked; no modulo bias is introduced for dyadic n.
 * These are sampled estimates, not exhaustive checks or rigorous bounds.
 */
#include <stdint.h>
#include <stdio.h>
#include <math.h>
static uint64_t state=20261028;
static uint64_t rng(void){uint64_t z=(state+=UINT64_C(0x9e3779b97f4a7c15));z=(z^(z>>30))*UINT64_C(0xbf58476d1ce4e5b9);z=(z^(z>>27))*UINT64_C(0x94d049bb133111eb);return z^(z>>31);}
static int len(uint64_t n,uint64_t m){int l=0;while(m){m=n%m;l++;}return l;}
int main(void){
 const unsigned samples=1000000;
 puts("k,samples,mean_difference,se,estimated_increment");
 for(unsigned k=29;k<=62;k++){
 uint64_t n=UINT64_C(1)<<k;long long sum=0,sum2=0;
 for(unsigned j=0;j<samples;j++){uint64_t m=(rng()&(n-1))+1;int d=len(2*n,m)-len(n,m);sum+=d;sum2+=(long long)d*d;}
 double mean=(double)sum/samples, se=sqrt(((double)sum2/samples-mean*mean)/(samples-1));
 printf("%u,%u,%.12f,%.12f,%.12f\n",k,samples,mean,se,.5-.5/n+mean);fflush(stdout);
 }
}
