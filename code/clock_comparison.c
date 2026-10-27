/* Compare finite dyadic nonterminal lengths with the continuous metric clock.
 * Grid histograms are exact integer enumerations. Model probabilities and
 * differences use double precision: this experiment is not a proof of a sign.
 * Counts >= CAP are combined; all reported caps are <= CAP, so this does not
 * alter the quantities computed (apart from floating-point rounding).
 * A positive capped difference means E min(X_model,t) - E min(L_grid-1,t).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CAP 64
static double p[32][CAP+1], out[CAP+1];
static void model(unsigned D){
 memset(p,0,sizeof p);memset(out,0,sizeof out);
 for(unsigned v=0;v<D;v++)p[v][0]=ldexp(1.0,-(int)v-1);
 out[0]=ldexp(1.0,-(int)D);
 unsigned prev=D-1;
 for(uint32_t q=1;q<(1u<<D);q++){
  unsigned maxs=D-(32-__builtin_clz(q));
  for(unsigned s=maxs+1;s<=prev;s++)for(unsigned l=0;l<=CAP;l++){out[l]+=p[s][l];p[s][l]=0;}
  prev=maxs;
  unsigned v=__builtin_ctz(q);double f=1.0/(q+1.0);
  for(int s=(int)maxs;s>=0;s--)for(int l=CAP;l>=0;l--){
   double w=p[s][l]*f;p[s][l]-=w;unsigned next=l==CAP?CAP:l+1;
   if((unsigned)s+v<=maxs)p[s+v][next]+=w;else out[next]+=w;
  }
 }
 for(unsigned s=0;s<D;s++)for(unsigned l=0;l<=CAP;l++)out[l]+=p[s][l];
}
int main(int argc,char **argv){
 unsigned maxk=argc>1?(unsigned)atoi(argv[1]):24;if(maxk<2||maxk>26)return 2;
 puts("k,maximum_nonterminal,model_mass,cdf_min_difference,cdf_min_at,capped_min_difference_after_one,capped_min_at,grid_nonterminal_mean,model_mean_capped_at_grid_max");
 for(unsigned k=2;k<=maxk;k++){
  uint32_t N=1u<<k;uint16_t *L=calloc((size_t)N+1,sizeof *L);if(!L)return 3;
  uint32_t hist[CAP+1]={0};unsigned max=0;double mean=0;
  for(uint32_t b=1;b<=N;b++){
   L[b]=1+L[N%b];unsigned j=L[b]-1;if(j>CAP)return 4;
   hist[j]++;if(j>max)max=j;mean+=j;
  }
  free(L);mean/=N;model(k-1);
  double total=0,cd=0,cap=0,cdmin=1,capmin=1,modelcap=0;unsigned cdat=0,capat=0;
  for(unsigned j=0;j<=CAP;j++){
   total+=out[j];modelcap+=(j<max?j:max)*out[j];
   if(j<max){cd+=(double)hist[j]/N-out[j];cap+=cd;
    if(cd<cdmin){cdmin=cd;cdat=j;}
    if(j>0&&cap<capmin){capmin=cap;capat=j+1;}
   }
  }
  if(fabs(total-1)>1e-10)return 5;
  if(max<2){capmin=0;capat=1;}
  printf("%u,%u,%.17g,%.17g,%u,%.17g,%u,%.15f,%.15f\n",k,max,total,cdmin,cdat,capmin,capat,mean,modelcap);fflush(stdout);
 }
 return 0;
}
