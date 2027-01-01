// Exact diagonal-dominance test of a rounded Cholesky witness on each phase line.
// Input: 15 complex64 values per row, or 15 pairs stored as real,imag,real,imag.
// A failed proposal is inconclusive. Only a verified integer witness is accepted.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <cstring>
#include <limits>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#endif
using I=__int128_t;
using L=long long;
constexpr L S=1LL<<47,Q=1LL<<21;
constexpr int N=15;
static_assert(std::numeric_limits<float>::is_iec559 && sizeof(float)==4);
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
int g[N][N]={};
I mag(I x){return x<0?-x:x;}
void check(bool ok){if(!ok){std::fprintf(stderr,"bad input or inconclusive witness\n");std::exit(2);}}
bool certify(const float *a, int mode){
 L x[N],y[N],l[N][N]={};
 for(int t=0;t<N;t++){
   double u=a[0],v=a[1];a+=2;
   if(mode){
     double b=a[0],c=mode==1?-a[1]:a[1];a+=2;
     double r=u*b-v*c;v=v*b+u*c;u=r;
   }
   int e=0;double p=std::frexp(std::fmax(std::abs(u),std::abs(v)),&e);
   check(std::isfinite(u)&&std::isfinite(v)&&p>=.5);
   // Each scaled true component differs from its integer by < 2.
   // Float products are exact doubles. Only their addition may round.
   x[t]=L(std::ldexp(u,47-e));y[t]=L(std::ldexp(v,47-e));
   check(std::abs(x[t])<=S&&std::abs(y[t])<=S);
 }
 auto dot=[&](int i,int j){return I(x[i])*x[j]+I(y[i])*y[j];};
 // Proposal only. Subtract slightly more than 2^-21.
 double r[N][N]={};
 for(int i=0;i<N;i++)for(int j=std::max(0,i-5);j<=i;j++){
   double z=(g[i][j]-(i==j?1.0625/Q:0.0))*double(dot(i,j));
   for(int k=std::max(0,i-5);k<j;k++)z-=r[i][k]*r[j][k];
   if(i==j && !(z>0))return false;
   r[i][j]=i==j?std::sqrt(z):z/r[j][j];
   if(!(std::abs(r[i][j])<double(1LL<<53)))return false;
   l[i][j]=std::llround(r[i][j]);
 }
 // A dot error is at most 8*S+8. Multiplier magnitude < 253.
 // All integer products, sums and row bounds fit in 128 signed bits.
 const I err=(8*I(S)+8)*253+1;
 for(int i=0;i<N;i++){
   I left=0;
   for(int j=std::max(0,i-5);j<=std::min(N-1,i+5);j++){
     I z=dot(i,j)*g[i][j]-(i==j?dot(i,i)/Q:0);
     for(int k=std::max(0,std::max(i,j)-5);k<=std::min(i,j);k++)z-=I(l[i][k])*l[j][k];
     left+=(i==j?z:-mag(z))-err;
   }
   if(left<=0)return false;
 }
 return true;
}
int main(){
#ifdef _WIN32
 check(_setmode(_fileno(stdin),_O_BINARY)!=-1);
#endif
 int c[]={1,-5,10,-10,5,-1};
 for(int t=0;t<10;t++)for(int i=0;i<6;i++)for(int j=0;j<6;j++)g[t+i][t+j]+=c[i]*c[j];
 for(int mode=0;mode<3;mode++){
   int cnt=mode==0?49248:432,ok=0;
   for(int i=0;i<cnt;i++){
     float a[4*N];int d=mode?4*N:2*N;
     check(std::fread(a,sizeof(float),d,stdin)==size_t(d));
     if(certify(a,mode))++ok;
   }
   std::printf("%d %d %d\n",mode,ok,cnt);
 }
 // A constant phase must fail the exclusion since constant amplitudes work.
 float flat[2*N]={};for(int i=0;i<N;i++)flat[2*i]=1;
 check(!certify(flat,0));check(std::getchar()==EOF && !std::ferror(stdin));
}
