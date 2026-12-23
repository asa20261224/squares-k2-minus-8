/* verify_cover.c -- checker for the covering-measure certificate that serves every integer K >= 2nm+2
 *
 * Usage:  gcc -O3 -march=native -fopenmp verify_cover.c -o verify_cover -lm ;  ./verify_cover cert.txt [i0 i1]
 *
 * The certificate gives a non-negative measure mu_K on (0,K)^2 by unit blocks. The pattern of a block depends only on its
 * distances to the walls, a, b = min(distance, nm).
 *   area density: constant on cells of side 1/q.   line density: on the lines x = integer and y = integer, constant on pieces of length 1/q.
 *   block (nm,nm) (the centre) has density 1 and no lines.  For a >= nm the pattern has period 1 and is mirror symmetric.
 * What is checked (if all of it holds, s(K^2-c) = K for every integer K >= 2nm+2, where c is the largest integer below K^2 - mu_K((0,K)^2)):
 *   [1] the densities are non-negative and have the stated symmetries
 *   [2] total mass = K^2 - G with G independent of K (exact integer arithmetic), and the value of G
 *   [3] the row equalities a_j + V_j + L_{j+1} = 1 of the strip and the hypotheses of the edge lemma (exact integer arithmetic)
 *   [4] mu_K(Q) >= 1 for every closed unit square Q in (0,K)^2 (three variables: position and tilt), by branch and bound.
 *       For each box a lower bound "value at the centre - bounds on the derivatives x half-widths" is computed in double precision,
 *       and the box is accepted if the bound reaches the threshold below.
 *       Boxes arise from a 1/16 grid by halving only, so the difference between a box end in x or y and an integer is exact in double
 *       precision (for small tilt, terms such as (integer - x)/tan(theta) occur; their numerators carry no rounding error).
 *       The rounding of cos(theta), about 1.1e-16, can still be amplified by 1/theta. The threshold is therefore
 *       1e-11 + (3e-15 + 2e-14*(hx+hy))/theta, where theta is the tilt at the centre of the box.
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef long long ll; typedef __int128 LL;
static int q,N,n,nm; static ll SC; static double hc; static double *A1,*P,*DXm,*DXp,*DYm,*DYp,*LV,*SV;
static ll *BA,*BV,*BH; /* blocks a>=b : area[q*q], V[q] (line on the left edge), H[q] (line on the lower edge) */
#define AA(i,j) A1[(long)(i)*n+(j)]
static inline int bid(int a,int b){return a*(a+1)/2+b;}
static ll area(int a,int b,int u,int v){ if(a>=b) return BA[(long)bid(a,b)*q*q+u*q+v]; return BA[(long)bid(b,a)*q*q+v*q+u]; }
static ll vline(int a,int b,int v){ /* line x=a, cell v of row b */ if(a==0)return 0; if(a>=b) return BV[bid(a,b)*q+v]; return BH[bid(b,a)*q+v]; }
static int cap(int i){return i<nm?i:nm;}
static void die(const char*m){printf("NG: %s\n",m);exit(1);}
static void build(void){ N=nm+4; n=q*N; hc=1.0/q; long m=(long)n*n; A1=malloc(m*8);P=malloc((long)n*(n+1)*8);DXm=calloc(m,8);DXp=calloc(m,8);DYm=calloc(m,8);DYp=calloc(m,8);LV=calloc((long)(N+2)*n,8);SV=calloc((long)(N+2)*(n+1),8);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)AA(i,j)=(double)(area(cap(i/q),cap(j/q),i%q,j%q)-SC)/(double)SC;
  for(int j=0;j<n;j++){P[(long)j*(n+1)]=0;for(int i=0;i<n;i++)P[(long)j*(n+1)+i+1]=P[(long)j*(n+1)+i]+AA(i,j)*hc;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){ double a=AA(i,j),u; for(int d=-1;d<=1;d++){ if(j+d>=0&&j+d<n){ if(i>0){u=fabs(AA(i-1,j+d)-a);if(u>DXm[(long)i*n+j])DXm[(long)i*n+j]=u;} if(i<n-1){u=fabs(AA(i+1,j+d)-a);if(u>DXp[(long)i*n+j])DXp[(long)i*n+j]=u;} }
      if(i+d>=0&&i+d<n){ if(j>0){u=fabs(AA(i+d,j-1)-a);if(u>DYm[(long)i*n+j])DYm[(long)i*n+j]=u;} if(j<n-1){u=fabs(AA(i+d,j+1)-a);if(u>DYp[(long)i*n+j])DYp[(long)i*n+j]=u;} } } }
  for(int I=1;I<N;I++)for(int k=0;k<n;k++)LV[(long)I*n+k]=(double)vline(cap(I),cap(k/q),k%q)/(double)SC;
  for(int I=0;I<=N+1;I++){SV[(long)I*(n+1)]=0;for(int k=0;k<n;k++)SV[(long)I*(n+1)+k+1]=SV[(long)I*(n+1)+k]+LV[(long)I*n+k]*hc;} }
static inline double S(int I,double y){ if(I<1||I>=N) return 0; if(y<=0)return 0; double t=y*q; int k=(int)t; if(k>=n) return SV[(long)I*(n+1)+n]; return SV[(long)I*(n+1)+k]+LV[(long)I*n+k]*(y-k*hc); }
typedef struct {double Iy,I,K,aI,VI;} E;
static inline double port(double d1,double d2,double r){ /* fraction of linear path d1->d2 with d<=r */
  double lo=d1<d2?d1:d2,hi=d1<d2?d2:d1; if(hi<=r)return 1; if(lo>=r)return 0; return (r-lo)/(hi-lo); }
static E edge(double xa,double ya,double xb,double yb,double rx,double ry){
  E e={0,0,0,0,0}; double dx=xb-xa,dy=yb-ya; int i=(int)(xa*q),j=(int)(ya*q); if(i>n-1)i=n-1; if(j>n-1)j=n-1; double t=0; int guard=0;
  while(t<1&&guard++<200){ double tx=dx>1e-15?((i+1)*hc-xa)/dx:(dx<-1e-15?(i*hc-xa)/dx:2); double ty=dy>1e-15?((j+1)*hc-ya)/dy:(dy<-1e-15?(j*hc-ya)/dy:2);
    double t2=tx<ty?tx:ty; if(t2>1)t2=1; if(t2<t)t2=t; 
    if(t2>t){ double a=AA(i,j),x1=xa+dx*t,x2=xa+dx*t2,y1=ya+dy*t,y2=ya+dy*t2,L=t2-t; double p0=P[(long)j*(n+1)+i];
      e.Iy+=(y2-y1)*(p0+a*(0.5*(x1+x2)-i*hc)); e.I+=a*L; e.K+=a*0.5*(t2*t2-t*t); e.aI+=fabs(a)*L;
      double l1=x1-i*hc,l2=x2-i*hc,b1=y1-j*hc,b2=y2-j*hc; long k=(long)i*n+j; double v=0;
      if(DXm[k]>0)v+=DXm[k]*port(l1,l2,rx); if(DXp[k]>0)v+=DXp[k]*port(hc-l1,hc-l2,rx); if(DYm[k]>0)v+=DYm[k]*port(b1,b2,ry); if(DYp[k]>0)v+=DYp[k]*port(hc-b1,hc-b2,ry); e.VI+=v*L; }
    t=t2; if(t>=1)break; if(tx<=ty)i+=dx>0?1:-1; else j+=dy>0?1:-1; if(i<0||j<0||i>=n||j>=n)break; }
  return e; }
/* min over w in [wlo,whi] of S_a(Hi(w)) - S_b(Lo(w)) */

static double minT(int a,int b,double wlo,double whi,double Yl,double Yh,double cm,double cp,double sm,double sp,double scm,double dm,double dp,double t2){
  int za=(a<1||a>=N),zb=(b<1||b>=N); if(za&&zb) return 0;
  double wT=Yl+scm-dp;                       /* f2 starts to fall here */
  double ws=wT+(dp-dm)/(1+t2);               /* crossing of f1 and f2; for w>=ws HIL is non-increasing */
  #define F1(w) ((w)+dm>Yl+sm?(w)+dm:Yl+sm)
  #define F2(w) ({double _o=(w)-wT; double _t=Yl+scm-(_o>0?_o*t2:0); _t<Yl+cm?Yl+cm:_t;})
  #define HIL(w) ({double _a=F1(w),_t=F2(w); _a<_t?_a:_t;})
  #define LOU(w) ({double _f=(w)<Yh+cp?(w):Yh+cp; double _o=Yh-(w); double _s=Yh+(_o>0?_o*t2:0); if(_s>Yh+sp)_s=Yh+sp; _f>_s?_f:_s;})
  #define G(w) ((za?0:S(a,HIL(w)))-(zb?0:S(b,LOU(w))))
  double m=G(wlo),u=G(whi); if(u<m)m=u;
  /* w<=Yh: G non-decreasing (left end is enough). w>=ws: G non-increasing (right end is enough). between: piecewise linear, test all kinks */
  double lo=wlo>Yh?wlo:Yh,hi=whi<ws?whi:ws; if(lo>hi) { /* ranges wholly on one monotone side, or degenerate: test both kinks if inside */
     if(Yh>wlo&&Yh<whi){u=G(Yh);if(u<m)m=u;} if(ws>wlo&&ws<whi){u=G(ws);if(u<m)m=u;} return m; }
  u=G(lo);if(u<m)m=u; u=G(hi);if(u<m)m=u; double w=Yl+sm-dm; if(w>lo&&w<hi){u=G(w);if(u<m)m=u;} w=Yh+cp; if(w>lo&&w<hi){u=G(w);if(u<m)m=u;} w=wT; if(w>lo&&w<hi){u=G(w);if(u<m)m=u;}
  for(int k=(int)(lo*q);k*hc<hi;k++){w=k*hc; if(w>lo){u=G(w);if(u<m)m=u;}} for(int k=(int)((lo+dm)*q);k*hc-dm<hi;k++){w=k*hc-dm;if(w>lo){u=G(w);if(u<m)m=u;}}
  return m; }
static double lines_lb(double Xl,double Xh,double Yl,double Yh,double tl,double th){
  double cm=cos(th),cp=cos(tl),sm=sin(tl),sp=sin(th),scm=sm+cp,dm=tan(tl/2),dp=tan(th/2),t2=tan(th)*tan(th); double ctl=tl>0?cos(tl)/sin(tl):1e200,cth=th>0?cos(th)/sin(th):1e200;
  double tot=0; int j0=(int)Xl,j1=(int)(Xh+sin(th)+cos(th)+1e-12);
  for(int j=j0;j<=j1;j++){ double a=Xl-j,b=Xh-j; double wl=Yl+cm+(a>=0?a*cth:a*ctl),wh=Yh+cp+(b>=0?b*ctl:b*cth); tot+=minT(j+1<=j1?j+1:0,j>j0?j:0,wl,wh,Yl,Yh,cm,cp,sm,sp,scm,dm,dp,t2); }
  int i0=(int)Yl,i1=(int)(Yh+sin(th)+cos(th)+1e-12); double sdl=sm-dm,sdh=sp-dp;
  for(int i=i0;i<=i1;i++){ double a=i-Yh,b=i-Yl; double wl=Xl+sdl+(a>=0?a*cth:a*ctl),wh=Xh+sdh+(b>=0?b*ctl:b*cth); tot+=minT(i>i0?i:0,i+1<=i1?i+1:0,wl,wh,Xl,Xh,cm,cp,sm,sp,scm,dm,dp,t2); }
  return tot; }

static double area_parts(double x,double y,double t,double hx,double hy,double ht,double*gr,double*va){
  double c=cos(t),s=sin(t),rx=hx+ht,ry=hy+ht; E e1=edge(x,y+c,x+s,y,rx,ry),e2=edge(x+s,y,x+s+c,y+s,rx,ry),e3=edge(x+s+c,y+s,x+c,y+s+c,rx,ry),e4=edge(x+c,y+s+c,x,y+c,rx,ry);
  double F=e1.Iy+e2.Iy+e3.Iy+e4.Iy; gr[0]=-c*e1.I+s*e2.I+c*e3.I-s*e4.I; gr[1]=-s*e1.I-c*e2.I+s*e3.I+c*e4.I;
  gr[2]=s*s*e1.I-e1.K + s*c*e2.I-e2.K + c*c*e3.I-e3.K + (1-s*c)*e4.I-e4.K;
  double sa=e1.aI+e2.aI+e3.aI+e4.aI, Vt=e1.VI+e2.VI+e3.VI+e4.VI; va[0]=(c+ht)*(e1.VI+e3.VI)+(s+ht)*(e2.VI+e4.VI)+ht*sa; va[1]=(s+ht)*(e1.VI+e3.VI)+(c+ht)*(e2.VI+e4.VI)+ht*sa; va[2]=Vt+ht*sa; return F; }
static double area_lb(double x,double y,double t,double hx,double hy,double ht,double*Dc,double*g){ double gr[3],va[3],F=area_parts(x,y,t,hx,hy,ht,gr,va); if(Dc)*Dc=F; for(int i=0;i<3;i++)g[i]=fabs(gr[i])+va[i]; return F-hx*g[0]-hy*g[1]-ht*g[2]; }
/* exact value at a point */
double bb_point(double x,double y,double t){ double g[3],F; area_lb(x,y,t,0,0,0,&F,g); return F+lines_lb(x,x,y,y,t,t); }

typedef struct{double x,y,t,hx,hy,ht;}Box;
typedef struct{double v,g[3],rem;}Lz;
static inline double Tat(int I,double z,int*k){ if(I<1||I>=N){*k=0;return 0;} double zq=z*q; int kk=zq<0?-1:zq>=n?n:(int)zq; *k=kk; return kk>=0&&kk<n?LV[(long)I*n+kk]:0; } /* k = -1 below the line, k = n above it: slope 0 */
/* lower bound data of sign*S_I(z(p)) over the box: value at centre, gradient added to G, error added to *err */
static void addend(int I,int sg,const Lz*z,const Box*b,double*val,double*G,double*err,double*w){ if(I<1||I>=N)return; int k; double T=Tat(I,z->v,&k); *val+=sg*S(I,z->v); for(int i=0;i<3;i++)G[i]+=sg*T*z->g[i];
  double r=fabs(z->g[0])*b->hx+fabs(z->g[1])*b->hy+fabs(z->g[2])*b->ht+z->rem; const double*L=LV+(long)I*n; double eu=0,ed=0,p; int m; for(m=k+1;m<=n;m++){ p=m*hc-z->v; if(p>=r)break; double len=m==n||r-p<hc?r-p:hc; double Tm=m<n?L[m]:0; double d=sg>0?T-Tm:Tm-T; if(d>0)eu+=d*len; }
  for(m=k-1;m>=-1;m--){ p=z->v-(m+1)*hc; if(p>=r)break; double len=m<0||r-p<hc?r-p:hc; double Tm=m>=0?L[m]:0; double d=sg>0?Tm-T:T-Tm; if(d>0)ed+=d*len; }
  double e=eu>ed?eu:ed; *err+=e+T*z->rem; if(e>0&&w){ w[0]+=e*fabs(z->g[0])*b->hx/r; w[1]+=e*fabs(z->g[1])*b->hy/r; w[2]+=e*fabs(z->g[2])*b->ht/r; } }
static double comb_lb(const Box*b,double F,const double*gA,const double*vA,double*wout){
  double tl=b->t-b->ht; if(tl<0.5*b->ht||tl<=1e-9) return -1e18; double x=b->x,y=b->y,c=cos(b->t),s=sin(b->t),tn=s/c,ct=c/s,hx=b->hx,hy=b->hy,ht=b->ht,sl=sin(tl),is2=1/(sl*sl),is3=is2/sl,s2=s*s,c2=c*c;
  double base=F-hx*vA[0]-hy*vA[1]-ht*vA[2];
  double m2=ht*ht*0.5; /* vertex intervals */
  double xB0=x+s-hx-ht,xB1=x+s+hx+ht,xT0=x+c-hx-ht,xT1=x+c+hx+ht,xR0=x+s+c-hx-ht,xR1=x+s+c+hx+ht, yL0=y+c-hy-ht,yL1=y+c+hy+ht,yR0=y+s-hy-ht,yR1=y+s+hy+ht,yT0=y+s+c-hy-ht,yT1=y+s+c+hy+ht;
  struct {int J,vert,opt; int nu,nv; Lz u[2],v[2];} L[8]; int nL=0;
  for(int J=(int)floor(x-hx)+1;J<=xR1&&nL<4;J++){ if(J<1||J>=N)continue; int o=(J<=x+hx)||(J>=xR0); double d=J-x,D=fabs(d)+hx; L[nL].J=J;L[nL].vert=1;L[nL].opt=o;int nu=0,nv=0;
    if(J<=xB1){ Lz*z=&L[nL].v[nv++]; z->v=y+c-d*ct; z->g[0]=ct;z->g[1]=1;z->g[2]=-s+d/s2; z->rem=m2*(1+2*D*is3)+ht*hx*is2; }
    if(J>=xB0){ Lz*z=&L[nL].v[nv++]; z->v=y+(d-s)*tn; z->g[0]=-tn;z->g[1]=1;z->g[2]=d/c2-s-s/c2; z->rem=m2*(4*D+5.25)+2*ht*hx; }
    if(J<=xT1){ Lz*z=&L[nL].u[nu++]; z->v=y+c+d*tn; z->g[0]=-tn;z->g[1]=1;z->g[2]=-s+d/c2; z->rem=m2*(1+4*D)+2*ht*hx; }
    if(J>=xT0){ Lz*z=&L[nL].u[nu++]; double e=d-c; z->v=y+s+c-e*ct; z->g[0]=ct;z->g[1]=1;z->g[2]=-s+e/s2; z->rem=m2*(1+1/sl+2*(fabs(e)+hx+ht)*is3)+ht*hx*is2; }
    L[nL].nu=nu;L[nL].nv=nv; nL++; }
  for(int J=(int)floor(y-hy)+1;J<=yT1&&nL<8;J++){ if(J<1||J>=N)continue; int o=(J<=y+hy)||(J>=yT0); double d=J-y,D=fabs(d)+hy; L[nL].J=J;L[nL].vert=0;L[nL].opt=o;int nu=0,nv=0;
    if(J<=yL1){ Lz*z=&L[nL].v[nv++]; double e=c-d; z->v=x+e*tn; z->g[0]=1;z->g[1]=tn;z->g[2]=-s*tn+e/c2; z->rem=m2*(3.6+4*(fabs(e)+hy+ht))+2*ht*hy; }
    if(J>=yL0){ Lz*z=&L[nL].v[nv++]; double e=d-c; z->v=x+e*ct; z->g[0]=1;z->g[1]=-ct;z->g[2]=c-e/s2; z->rem=m2*(1+1/sl+2*(fabs(e)+hy+ht)*is3)+ht*hy*is2; }
    if(J<=yR1){ Lz*z=&L[nL].u[nu++]; z->v=x+s+d*ct; z->g[0]=1;z->g[1]=-ct;z->g[2]=c-d/s2; z->rem=m2*(1+2*D*is3)+ht*hy*is2; }
    if(J>=yR0){ Lz*z=&L[nL].u[nu++]; double e=d-s; z->v=x+s+c-e*tn; z->g[0]=1;z->g[1]=tn;z->g[2]=c-e/c2; z->rem=m2*(2.42+4*(fabs(e)+hy+ht))+2*ht*hy; }
    L[nL].nu=nu;L[nL].nv=nv; nL++; }
  double best=-1e18; int hasopt=0; for(int i=0;i<nL;i++)hasopt|=L[i].opt;
  for(int inc=0;inc<=hasopt;inc++){ /* inc=0: leave out the optional lines, inc=1: keep them */
    int id[8],m=0; for(int i=0;i<nL;i++) if(!L[i].opt||inc) id[m++]=i; int nc=1; for(int i=0;i<m;i++)nc*=L[id[i]].nu*L[id[i]].nv; if(nc>64)continue; double mn=1e18,ww[3]={0,0,0};
    for(int k=0;k<nc;k++){ int r=k; double G[3]={gA[0],gA[1],gA[2]},val=0,err=0,w[3]={0,0,0}; for(int i=0;i<m;i++){ int a=r%L[id[i]].nu; r/=L[id[i]].nu; int d=r%L[id[i]].nv; r/=L[id[i]].nv; addend(L[id[i]].J,1,&L[id[i]].u[a],b,&val,G,&err,w); addend(L[id[i]].J,-1,&L[id[i]].v[d],b,&val,G,&err,w); }
      double lb=base+val-err-hx*fabs(G[0])-hy*fabs(G[1])-ht*fabs(G[2]); if(lb<mn){mn=lb; ww[0]=w[0]+hx*(fabs(G[0])+vA[0]);ww[1]=w[1]+hy*(fabs(G[1])+vA[1]);ww[2]=w[2]+ht*(fabs(G[2])+vA[2]);} }
    if(mn>best){best=mn; if(wout){wout[0]=ww[0];wout[1]=ww[1];wout[2]=ww[2];}} }
  return best; }
static const int use_new=1;
/* returns lower bound; *kind=1 if the combined bound was the better one, w = contribution of each half width */
static inline double box_lb2(const Box*b,double*w,int*kind){ double gA[3],vA[3]; double F=area_parts(b->x,b->y,b->t,b->hx,b->hy,b->ht,gA,vA); double tl=b->t-b->ht,th=b->t+b->ht; if(tl<0)tl=0; double xl=b->x-b->hx,yl=b->y-b->hy; if(xl<0)xl=0; if(yl<0)yl=0;
  double o=F-b->hx*(fabs(gA[0])+vA[0])-b->hy*(fabs(gA[1])+vA[1])-b->ht*(fabs(gA[2])+vA[2])+lines_lb(xl,b->x+b->hx,yl,b->y+b->hy,tl,th); *kind=0; if(!use_new)return o; double nw=comb_lb(b,F,gA,vA,w); if(nw>o){*kind=1;return nw;} return o; }
static inline double box_lb(const Box*b,double*g){ int k; double w[3]; return box_lb2(b,w,&k); }
/* every cell that the box can touch has density >= 1 (deviation >= 0): D>=0 because line densities are >=0 */
static int trivial(const Box*b){ double w=sin(b->t+b->ht)+cos(b->t+b->ht); if(b->t+b->ht>0.7854)w=1.4143; double xl=b->x-b->hx,yl=b->y-b->hy; if(xl<0||yl<0)return 0; int i0=(int)(xl*q),j0=(int)(yl*q),i1=(int)((b->x+b->hx+w)*q),j1=(int)((b->y+b->hy+w)*q); if(i1>n-1)i1=n-1; if(j1>n-1)j1=n-1; for(int i=i0;i<=i1;i++)for(int j=j0;j<=j1;j++) if(AA(i,j)<0)return 0; return 1; }
/* near-degenerate region handled by the lemma */
static double LT=0,LD=0; static int NM=0;
static int near0(double lo,double hi){ /* whole interval within LD of an integer j in 0..NM-1 (from above for j=0) */ double f=floor(lo+LD); if(f>NM-1||f<0)return 0; return (lo>=f-LD)&&(hi<=f+LD); }
static int lemma(const Box*b){ if(LT<=0||b->t+b->ht>LT)return 0; double xl=b->x-b->hx,yl=b->y-b->hy; if(xl>=NM-hc&&near0(yl,b->y+b->hy))return 1; if(yl>=NM-hc&&near0(xl,b->x+b->hx))return 1; return 0; }

/* branch and bound over start cell (i,j). stats: boxes, unresolved, worst value seen, fails, lemma boxes, trivial boxes, accepted volume */
long bb_cell(int i,int j,int nsx,int nst,double accept,long maxbox,double hmin,double*stats,double*fails,int maxfail){
  double tmax=atan(1.0); long total=0,nlem=0,ntri=0; int nf=0; double worst=1e9,vol=0; long unresolved=0; int stop=0; int tasks=nsx*nsx*nst;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:total,unresolved,nlem,ntri,vol) reduction(min:worst)
  for(int k=0;k<tasks;k++){ if(stop)continue; int kx=k%nsx,ky=(k/nsx)%nsx,kt=k/(nsx*nsx); int cap=4096,sp=0; Box*st=malloc(cap*sizeof(Box)); double hh=0.5/nsx,ht=0.5*tmax/nst; Box b0={i+(kx+0.5)/nsx,j+(ky+0.5)/nsx,(kt+0.5)*tmax/nst,hh,hh,ht}; st[sp++]=b0; long cnt=0;
    while(sp>0){ Box b=st[--sp]; double v3=b.hx*b.hy*b.ht; if(lemma(&b)){nlem++;vol+=v3;continue;} if(trivial(&b)){ntri++;vol+=v3;continue;} double w[3]={0,0,0}; int kind; double lb=box_lb2(&b,w,&kind),acc=accept+(3e-15+2e-14*(b.hx+b.hy))/b.t; cnt++; if(lb>=acc){vol+=v3;continue;} if(stop)break;
      double v=bb_point(b.x,b.y,b.t); if(v<worst)worst=v;
      if(v<accept||(b.hx<hmin&&b.hy<hmin&&b.ht<hmin)||cnt>maxbox){ unresolved++; 
        #pragma omp critical
        { if(nf<maxfail){double*f=fails+5*nf;f[0]=b.x;f[1]=b.y;f[2]=b.t;f[3]=v;f[4]=lb;nf++;} else stop=1; }
        if(cnt>maxbox)break; continue; }
      int bd=0; Box c1,c2; double hv[3]={b.hx,b.hy,b.ht},hm=hv[0]>hv[1]?hv[0]:hv[1]; if(hv[2]>hm)hm=hv[2]; int al[3]; for(int d=0;d<3;d++)al[d]=hv[d]*1024>=hm; /* never let a box get flatter than 1:1024 */
      if(kind==1){ double best=-1; for(int d=0;d<3;d++) if(al[d]&&w[d]>best){best=w[d];bd=d;} }
      #define SPLIT(d) { c1=c2=b; if(d==0){c1.hx=c2.hx=b.hx/2;c1.x-=c1.hx;c2.x+=c2.hx;} else if(d==1){c1.hy=c2.hy=b.hy/2;c1.y-=c1.hy;c2.y+=c2.hy;} else {c1.ht=c2.ht=b.ht/2;c1.t-=c1.ht;c2.t+=c2.ht;} }
      if(kind==0){ double best=-1e18; for(int d=0;d<3;d++){ if(!al[d])continue; SPLIT(d); double ww[3]; int kk; double a=box_lb2(&c1,ww,&kk),z=box_lb2(&c2,ww,&kk); cnt+=2; double mn=a<z?a:z,mx=a<z?z:a; double sc=(mn<acc?mn:acc)+(mx<acc?mx:acc); if(sc>best){best=sc;bd=d;} } }
      SPLIT(bd); if(sp+2>=cap){cap*=2;st=realloc(st,cap*sizeof(Box));} st[sp++]=c1;st[sp++]=c2; }
    free(st); total+=cnt; }
  stats[0]=total;stats[1]=unresolved;stats[2]=worst;stats[3]=nf;stats[4]=nlem;stats[5]=ntri;stats[6]=vol*8/tmax; return total; }

/* ---------------------------------------------------------------- exact checks */
static ll bot(int j,int x){return area(nm,cap(j),x,0);} static ll Tb(int j,int v){return vline(nm,cap(j),v);} static ll Sh(int j,int x){ return j>=nm||j<1?0:BH[bid(nm,j)*q+x]; }
static void prfrac(LL a,LL b){ /* a/b */ printf("%.12f",(double)a/(double)b); }
int main(int argc,char**argv){ if(argc<2){fprintf(stderr,"usage: %s cert.txt [i0 i1]\n",argv[0]);return 2;} FILE*f=fopen(argv[1],"r"); if(!f)die("cannot open"); char tag[16]; if(fscanf(f,"%15s %d %d %lld",tag,&nm,&q,&SC)!=4||strcmp(tag,"COVER"))die("header"); int nb=(nm+1)*(nm+2)/2; BA=calloc((long)nb*q*q,8);BV=calloc((long)nb*q,8);BH=calloc((long)nb*q,8);
  for(int k=0;k<nb;k++){int a,b; if(fscanf(f,"%15s %d %d",tag,&a,&b)!=3||strcmp(tag,"B")||a<b||a>nm)die("block"); int id=bid(a,b); for(int i=0;i<q*q;i++)if(fscanf(f,"%lld",&BA[(long)id*q*q+i])!=1)die("area"); for(int i=0;i<q;i++)if(fscanf(f,"%lld",&BV[id*q+i])!=1)die("V"); for(int i=0;i<q;i++)if(fscanf(f,"%lld",&BH[id*q+i])!=1)die("H");} fclose(f);
  ll mxd=0; /* [1] */
  for(int a=0;a<=nm;a++)for(int b=0;b<=a;b++){ int id=bid(a,b); for(int u=0;u<q;u++){ for(int v=0;v<q;v++){ ll z=BA[(long)id*q*q+u*q+v]; if(z<0)die("negative area density"); if(z>mxd)mxd=z; if(a==b&&z!=BA[(long)id*q*q+v*q+u])die("diagonal symmetry"); if(a==nm&&z!=BA[(long)id*q*q+(q-1-u)*q+v])die("strip symmetry"); if(a==nm&&b==nm&&z!=SC)die("centre density"); }
      ll V=BV[id*q+u],H=BH[id*q+u]; if(V<0||H<0)die("negative line density"); if(a==0&&V)die("line on the wall"); if(b==0&&H)die("line on the wall"); if(a==b&&V!=H)die("diagonal symmetry of lines"); if(a==nm&&H!=BH[id*q+q-1-u])die("strip symmetry of H"); if(a==nm&&b==nm&&(V||H))die("lines in the centre"); } }
  printf("[1] nm=%d q=%d scale=%lld  max density %.4f : non-negative, symmetric  OK\n",nm,q,SC,(double)mxd/SC);
  /* [2] mass, units 1/(SC q^2) */
  LL M[3]; int K0=2*nm+2; for(int d=0;d<3;d++){ int K=K0+d; LL m=0; for(int a=0;a<=nm;a++)for(int b=0;b<=nm;b++){ ll na=a<nm?2:K-2*nm,nbb=b<nm?2:K-2*nm,ma=a<nm?2:K-2*nm+1; LL s=0; for(int u=0;u<q;u++)for(int v=0;v<q;v++)s+=area(a,b,u,v); m+=s*na*nbb; if(a>=1){ s=0; for(int v=0;v<q;v++)s+=vline(a,b,v); m+=2*s*q*ma*nbb; } } M[d]=m; }
  LL U=(LL)SC*q*q,G0=(LL)K0*K0*U-M[0],G1=(LL)(K0+1)*(K0+1)*U-M[1],G2=(LL)(K0+2)*(K0+2)*U-M[2]; if(G0!=G1||G1!=G2)die("K^2 - mass depends on K"); int c=(int)(G0/U); if((LL)c*U==G0)c--; 
  printf("[2] total mass = K^2 - G for all K>=%d (exact), G = %lld / %lld = ",K0,(ll)G0,(ll)U); prfrac(G0,U); printf("  OK\n");
  /* [3] rows and lemma hypotheses, exact integers. units: 1/(2 q^2 SC) for first-order terms */
  for(int j=0;j<nm;j++){ LL s=0; for(int u=0;u<q;u++)for(int v=0;v<q;v++)s+=area(nm,j,u,v); for(int v=0;v<q;v++)s+=(LL)q*(vline(nm,j,v)+Sh(j+1,v)); if(s!=U)die("row equality a_j+V_j+L_{j+1}=1"); }
  LL kmin=(LL)1<<100,bmin=kmin; ll smin=1LL<<62; double Bm=1,Tm=0,Sm=0;
  for(int j=0;j<nm;j++){ LL be=0; for(int x=0;x<q;x++)be+=bot(j+1,x)-bot(j,x); be+=(LL)q*(Tb(j+1,0)-Tb(j,0)); if(be<bmin)bmin=be; /* unit 1/(q SC) */
    for(int k=0;k<q;k++){ LL r=0; for(int m=0;m<q;m++) r+=(LL)(2*m+1)*(bot(j+1,(k+m)%q)-bot(j,(k+m)%q)); /* unit 1/(2q^2 SC) */ if(k==0) r-=(LL)2*q*q*Tb(j,0); else r+=(LL)2*q*(q-k)*(Tb(j+1,0)-Tb(j,0));
      LL Sa=Sh(j+1,(k+q-1)%q),Sb=Sh(j+1,k),w=(LL)q*q; LL c4[4]={-w*Sa,-w*Sb,w*Sa-2*w*Sb,w*Sb-2*w*Sa}; for(int i=0;i<4;i++) if(r+c4[i]<kmin)kmin=r+c4[i]; }
    if(j>=1) for(int x=0;x<q;x++){ ll d=Sh(j,x)-Sh(j+1,x); if(d<smin)smin=d; } 
    for(int u=0;u<q;u++)for(int v=0;v<q;v++){ double z=(double)area(nm,j,u,v)/SC; if(z>Bm)Bm=z; } for(int v=0;v<q;v++){ double z=(double)vline(nm,j,v)/SC; if(z>Tm)Tm=z; z=(double)Sh(j,v)/SC; if(z>Sm)Sm=z; } }
  double ks=(double)kmin/(2.0*q*q)/SC,bs=(double)bmin/q/SC,sg=(double)smin/SC; if(!(kmin>0&&bmin>=0&&smin>0))die("lemma hypotheses C1-C3");
  for(int j=0;j<nm;j++){ for(int v=0;v<q;v++) if(area(nm-1,j,q-1,v)<area(nm,j,0,v))die("domination N (area)"); if(j>=1){ ll s1= j<nm-1? BH[bid(nm-1,j)*q+q-1] : BV[bid(nm-1,nm-1)*q+q-1]; if(s1<Sh(j,0))die("domination N (line)"); } }
  for(int u=0;u<q;u++) if(area(nm,nm-1,u,q-1)<SC)die("layer next to the centre"); if(area(nm-1,nm-1,q-1,q-1)<SC)die("layer corner");
  /* size of the near-degenerate region */
  double t1=ldexp(1.0,-10); for(;;t1/=2){ double t=t1*1.0001,h=1.0/q; int ok=(8*Bm+3*Tm+1)*t<=ks && 4*(2*Bm+Tm+Sm)*t<=sg && t+2*t*(Bm/2+Tm+Sm+1)/sg<h*0.99 && 2*(t+t1)*(2*Bm+2*Tm+Sm+1)<=sg; if(ok)break; if(t1<1e-9)die("lemma region too small"); }
  printf("[3] rows exact; kappa*=%.3e beta=%.3e sigma=%.3e (Bm=%.2f Tm=%.2f Sm=%.2f); lemma region: tilt,offset <= %.3e  OK\n",ks,bs,sg,Bm,Tm,Sm,t1);
  build(); NM=nm; LT=t1; LD=t1; int nsx=16, nst=2*nsx; while(0.5/nsx+0.5*atan(1.0)/nst>0.95/q){nsx*=2;nst=2*nsx;} /* power of two: every box boundary in x and y is an exact double */
  int i0=0,i1=nm; if(argc>=4){i0=atoi(argv[2]);i1=atoi(argv[3]);} double T0=omp_get_wtime(); double tot=0,worst=1e9; long unres=0; 
  for(int i=i0;i<=i1;i++){ double ci=0,wi=1e9; for(int j=0;j<=nm;j++){ if(i==nm&&j==nm)continue; double st[8],fl[50]; bb_cell(i,j,nsx,nst,1e-11,2000000000L,1e-12,st,fl,10); tot+=st[0];ci+=st[0]; if(st[2]<worst)worst=st[2]; if(st[2]<wi)wi=st[2]; unres+=(long)st[1]; if(st[1]>0||fabs(st[6]-1)>1e-9){ printf("    start cell (%d,%d): unresolved %ld, checked volume %.12f, e.g. x=%.12f y=%.12f theta=%.12f value %.3e\n",i,j,(long)st[1],st[6],fl[0],fl[1],fl[2],fl[3]); fflush(stdout); if(st[1]==0)unres++; } }
    printf("    start column %2d done: boxes %.3e, smallest mu(Q)-1 at box centres %.3e, %.0f s\n",i,ci,wi,omp_get_wtime()-T0); fflush(stdout); }
  if(unres){printf("NG: %ld boxes unresolved\n",unres);return 1;}
  printf("[4] mu(Q)>=1 for every closed unit square: OK  (boxes %.4e, %.0f s)\n",tot,omp_get_wtime()-T0);
  if(i0==0&&i1==nm) printf("VERIFIED: s(K^2-%d) = K for every integer K >= %d\n",c,K0); return 0; }
