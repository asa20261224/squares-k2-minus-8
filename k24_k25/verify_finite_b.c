/* verify_finite_b.c -- checks a certificate for one single K (same format as for verify_finite.c) with the evaluation and bound code of verify_cover.c
 *   gcc -O3 -march=native -fopenmp verify_finite_b.c -o verify_finite_b -lm ;  ./verify_finite_b cert.txt
 * The bounds and the acceptance threshold are those of PROOF.md, section 5. Written separately from verify_finite.c, which uses the evaluation
 * and bound code of verify2.c. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef long long ll; typedef __int128 LL;
static int q,N,n; static ll SC; static double hc; static double *A1,*P,*DXm,*DXp,*DYm,*DYp,*LV,*SV; static ll *QA,*QL; static int mq;
#define AA(i,j) A1[(long)(i)*n+(j)]
static void die(const char*m){printf("NG: %s\n",m);exit(1);}
static ll cellv(int i,int j){ int u=i<mq?i:n-1-i,v=j<mq?j:n-1-j; return QA[(long)u*mq+v]; }
static ll linev(int I,int k){ int J=I<=N/2?I:N-I,v=k<mq?k:n-1-k; return QL[(long)J*mq+v]; }
static void build(void){ hc=1.0/q; long m=(long)n*n; A1=malloc(m*8);P=malloc((long)n*(n+1)*8);DXm=calloc(m,8);DXp=calloc(m,8);DYm=calloc(m,8);DYp=calloc(m,8);LV=calloc((long)(N+2)*n,8);SV=calloc((long)(N+2)*(n+1),8);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)AA(i,j)=(double)(cellv(i,j)-SC)/(double)SC;
  for(int j=0;j<n;j++){P[(long)j*(n+1)]=0;for(int i=0;i<n;i++)P[(long)j*(n+1)+i+1]=P[(long)j*(n+1)+i]+AA(i,j)*hc;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){ double a=AA(i,j),u; for(int d=-1;d<=1;d++){ if(j+d>=0&&j+d<n){ if(i>0){u=fabs(AA(i-1,j+d)-a);if(u>DXm[(long)i*n+j])DXm[(long)i*n+j]=u;} if(i<n-1){u=fabs(AA(i+1,j+d)-a);if(u>DXp[(long)i*n+j])DXp[(long)i*n+j]=u;} }
      if(i+d>=0&&i+d<n){ if(j>0){u=fabs(AA(i+d,j-1)-a);if(u>DYm[(long)i*n+j])DYm[(long)i*n+j]=u;} if(j<n-1){u=fabs(AA(i+d,j+1)-a);if(u>DYp[(long)i*n+j])DYp[(long)i*n+j]=u;} } } }
  for(int I=1;I<N;I++)for(int k=0;k<n;k++)LV[(long)I*n+k]=(double)linev(I,k)/(double)SC;
  for(int I=0;I<=N+1;I++){SV[(long)I*(n+1)]=0;for(int k=0;k<n;k++)SV[(long)I*(n+1)+k+1]=SV[(long)I*(n+1)+k]+LV[(long)I*n+k]*hc;} }
static inline double S(int I,double y){ if(I<1||I>=N) return 0; if(y<=0)return 0; double t=y*q; int k=(int)t; if(k>=n) return SV[(long)I*(n+1)+n]; return SV[(long)I*(n+1)+k]+LV[(long)I*n+k]*(y-k*hc); }
typedef struct {double Iy,I,K,aI,VI;} E;
static inline double port(double d1,double d2,double r){ double lo=d1<d2?d1:d2,hi=d1<d2?d2:d1; if(hi<=r)return 1; if(lo>=r)return 0; return (r-lo)/(hi-lo); }
static E edge(double xa,double ya,double xb,double yb,double rx,double ry){
  E e={0,0,0,0,0}; double dx=xb-xa,dy=yb-ya; int i=(int)(xa*q),j=(int)(ya*q); if(i>n-1)i=n-1; if(j>n-1)j=n-1; double t=0; int guard=0;
  while(t<1&&guard++<200){ double tx=dx>1e-15?((i+1)*hc-xa)/dx:(dx<-1e-15?(i*hc-xa)/dx:2); double ty=dy>1e-15?((j+1)*hc-ya)/dy:(dy<-1e-15?(j*hc-ya)/dy:2);
    double t2=tx<ty?tx:ty; if(t2>1)t2=1; if(t2<t)t2=t;
    if(t2>t){ double a=AA(i,j),x1=xa+dx*t,x2=xa+dx*t2,y1=ya+dy*t,y2=ya+dy*t2,L=t2-t; double p0=P[(long)j*(n+1)+i];
      e.Iy+=(y2-y1)*(p0+a*(0.5*(x1+x2)-i*hc)); e.I+=a*L; e.K+=a*0.5*(t2*t2-t*t); e.aI+=fabs(a)*L;
      double l1=x1-i*hc,l2=x2-i*hc,b1=y1-j*hc,b2=y2-j*hc; long k=(long)i*n+j; double v=0;
      if(DXm[k]>0)v+=DXm[k]*port(l1,l2,rx);
      if(DXp[k]>0)v+=DXp[k]*port(hc-l1,hc-l2,rx);
      if(DYm[k]>0)v+=DYm[k]*port(b1,b2,ry);
      if(DYp[k]>0)v+=DYp[k]*port(hc-b1,hc-b2,ry);
      e.VI+=v*L; }
    t=t2; if(t>=1)break; if(tx<=ty)i+=dx>0?1:-1; else j+=dy>0?1:-1; if(i<0||j<0||i>=n||j>=n)break; }
  return e; }
static double minT(int a,int b,double wlo,double whi,double Yl,double Yh,double cm,double cp,double sm,double sp,double scm,double dm,double dp,double t2){
  int za=(a<1||a>=N),zb=(b<1||b>=N); if(za&&zb) return 0; double wT=Yl+scm-dp,ws=wT+(dp-dm)/(1+t2);
  #define F1(w) ((w)+dm>Yl+sm?(w)+dm:Yl+sm)
  #define F2(w) ({double _o=(w)-wT; double _t=Yl+scm-(_o>0?_o*t2:0); _t<Yl+cm?Yl+cm:_t;})
  #define HIL(w) ({double _a=F1(w),_t=F2(w); _a<_t?_a:_t;})
  #define LOU(w) ({double _f=(w)<Yh+cp?(w):Yh+cp; double _o=Yh-(w); double _s=Yh+(_o>0?_o*t2:0); if(_s>Yh+sp)_s=Yh+sp; _f>_s?_f:_s;})
  #define GG(w) ((za?0:S(a,HIL(w)))-(zb?0:S(b,LOU(w))))
  double m=GG(wlo),u=GG(whi); if(u<m)m=u; double lo=wlo>Yh?wlo:Yh,hi=whi<ws?whi:ws;
  if(lo>hi){ if(Yh>wlo&&Yh<whi){u=GG(Yh);if(u<m)m=u;} if(ws>wlo&&ws<whi){u=GG(ws);if(u<m)m=u;} return m; }
  u=GG(lo);if(u<m)m=u; u=GG(hi);if(u<m)m=u; double w=Yl+sm-dm; if(w>lo&&w<hi){u=GG(w);if(u<m)m=u;} w=Yh+cp; if(w>lo&&w<hi){u=GG(w);if(u<m)m=u;} w=wT; if(w>lo&&w<hi){u=GG(w);if(u<m)m=u;}
  for(int k=(int)(lo*q);k*hc<hi;k++){w=k*hc; if(w>lo){u=GG(w);if(u<m)m=u;}} for(int k=(int)((lo+dm)*q);k*hc-dm<hi;k++){w=k*hc-dm;if(w>lo){u=GG(w);if(u<m)m=u;}}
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
static double pointv(double x,double y,double t){ double g[3],v[3]; return area_parts(x,y,t,0,0,0,g,v)+lines_lb(x,x,y,y,t,t); }
typedef struct{double x,y,t,hx,hy,ht;}Box;
typedef struct{double v,g[3],rem;}Lz;
static inline double Tat(int I,double z,int*k){ if(I<1||I>=N){*k=0;return 0;} double zq=z*q; int kk=zq<0?-1:zq>=n?n:(int)zq; *k=kk; return kk>=0&&kk<n?LV[(long)I*n+kk]:0; } /* k = -1 below the line, k = n above it: slope 0 */
static void addend(int I,int sg,const Lz*z,const Box*b,double*val,double*G,double*err,double*w){ if(I<1||I>=N)return; int k; double T=Tat(I,z->v,&k); *val+=sg*S(I,z->v); for(int i=0;i<3;i++)G[i]+=sg*T*z->g[i];
  double r=fabs(z->g[0])*b->hx+fabs(z->g[1])*b->hy+fabs(z->g[2])*b->ht+z->rem; const double*L=LV+(long)I*n; double eu=0,ed=0,p; int m; for(m=k+1;m<=n;m++){ p=m*hc-z->v; if(p>=r)break; double len=m==n||r-p<hc?r-p:hc; double Tm=m<n?L[m]:0; double d=sg>0?T-Tm:Tm-T; if(d>0)eu+=d*len; }
  for(m=k-1;m>=-1;m--){ p=z->v-(m+1)*hc; if(p>=r)break; double len=m<0||r-p<hc?r-p:hc; double Tm=m>=0?L[m]:0; double d=sg>0?Tm-T:T-Tm; if(d>0)ed+=d*len; }
  double e=eu>ed?eu:ed; *err+=e+T*z->rem; if(e>0&&w){ w[0]+=e*fabs(z->g[0])*b->hx/r; w[1]+=e*fabs(z->g[1])*b->hy/r; w[2]+=e*fabs(z->g[2])*b->ht/r; } }
static double comb_lb(const Box*b,double F,const double*gA,const double*vA,double*wout){
  double tl=b->t-b->ht; if(tl<0.5*b->ht||tl<=1e-9) return -1e18; double x=b->x,y=b->y,c=cos(b->t),s=sin(b->t),tn=s/c,ct=c/s,hx=b->hx,hy=b->hy,ht=b->ht,sl=sin(tl),is2=1/(sl*sl),is3=is2/sl,s2=s*s,c2=c*c;
  double base=F-hx*vA[0]-hy*vA[1]-ht*vA[2],m2=ht*ht*0.5;
  double xB0=x+s-hx-ht,xB1=x+s+hx+ht,xT0=x+c-hx-ht,xT1=x+c+hx+ht,xR0=x+s+c-hx-ht,xR1=x+s+c+hx+ht,yL0=y+c-hy-ht,yL1=y+c+hy+ht,yR0=y+s-hy-ht,yR1=y+s+hy+ht,yT0=y+s+c-hy-ht,yT1=y+s+c+hy+ht;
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
  for(int inc=0;inc<=hasopt;inc++){ int id[8],m=0; for(int i=0;i<nL;i++) if(!L[i].opt||inc) id[m++]=i; int nc=1; for(int i=0;i<m;i++)nc*=L[id[i]].nu*L[id[i]].nv; if(nc>64)continue; double mn=1e18,ww[3]={0,0,0};
    for(int k=0;k<nc;k++){ int r=k; double G[3]={gA[0],gA[1],gA[2]},val=0,err=0,w[3]={0,0,0}; for(int i=0;i<m;i++){ int a=r%L[id[i]].nu; r/=L[id[i]].nu; int d=r%L[id[i]].nv; r/=L[id[i]].nv; addend(L[id[i]].J,1,&L[id[i]].u[a],b,&val,G,&err,w); addend(L[id[i]].J,-1,&L[id[i]].v[d],b,&val,G,&err,w); }
      double lb=base+val-err-hx*fabs(G[0])-hy*fabs(G[1])-ht*fabs(G[2]); if(lb<mn){mn=lb; ww[0]=w[0]+hx*(fabs(G[0])+vA[0]);ww[1]=w[1]+hy*(fabs(G[1])+vA[1]);ww[2]=w[2]+ht*(fabs(G[2])+vA[2]);} }
    if(mn>best){best=mn; if(wout){wout[0]=ww[0];wout[1]=ww[1];wout[2]=ww[2];}} }
  return best; }
static inline double box_lb2(const Box*b,double*w,int*kind){ double gA[3],vA[3]; double F=area_parts(b->x,b->y,b->t,b->hx,b->hy,b->ht,gA,vA); double tl=b->t-b->ht,th=b->t+b->ht; if(tl<0)tl=0; double xl=b->x-b->hx,yl=b->y-b->hy; if(xl<0)xl=0; if(yl<0)yl=0;
  double o=F-b->hx*(fabs(gA[0])+vA[0])-b->hy*(fabs(gA[1])+vA[1])-b->ht*(fabs(gA[2])+vA[2])+lines_lb(xl,b->x+b->hx,yl,b->y+b->hy,tl,th); *kind=0; double nw=comb_lb(b,F,gA,vA,w); if(nw>o){*kind=1;return nw;} return o; }
int main(int argc,char**argv){ char tag[16]; ll z; FILE*f=argc>1?fopen(argv[1],"r"):NULL; if(!f||fscanf(f,"%15s %d %d %lld",tag,&N,&q,&SC)!=4||strcmp(tag,"FINITE"))die("header"); int K=N; n=K*q; mq=(n+1)/2; int H=K/2; QA=malloc((size_t)mq*mq*8); QL=calloc((size_t)(H+1)*mq,8);
  for(long k=0;k<(long)mq*mq;k++) if(fscanf(f,"%lld",&QA[k])!=1||QA[k]<0)die("area"); for(int I=1;I<=H;I++)for(int v=0;v<mq;v++) if(fscanf(f,"%lld",&QL[(long)I*mq+v])!=1||QL[(long)I*mq+v]<0)die("line"); for(int i=0;i<mq;i++)for(int j=0;j<i;j++)if(QA[(long)i*mq+j]!=QA[(long)j*mq+i])die("symmetry");
  LL mass=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++)mass+=cellv(i,j); for(int I=1;I<K;I++)for(int k=0;k<n;k++)mass+=(LL)2*q*linev(I,k); LL U=(LL)SC*q*q,G=(LL)K*K*U-mass; if(G<=0)die("no gain"); int c=(int)((G-1)/U); printf("K=%d q=%d: K^2 - mass = %lld / %lld = %.12f, c = %d\n",K,q,(ll)G,(ll)U,(double)G/(double)U,c); (void)z; build();
  double tm=atan(1.0),T0=omp_get_wtime(); int nsx=16,nst=32; while(0.5/nsx+0.5*tm/nst>0.95/q){nsx*=2;nst*=2;} long tot=0,bad=0; double low=1e9; int hi=(K+1)/2;
  for(int i=0;i<hi;i++){ for(int j=0;j<hi;j++){ double vol=0;
      #pragma omp parallel for schedule(dynamic,2) reduction(+:tot,bad,vol) reduction(min:low)
      for(int k=0;k<nsx*nsx*nst;k++){ int cap=1024,sp=0; Box*st=malloc(cap*sizeof(Box)); Box b0={i+(k%nsx+0.5)/nsx,j+(k/nsx%nsx+0.5)/nsx,(k/(nsx*nsx)+0.5)*tm/nst,0.5/nsx,0.5/nsx,0.5*tm/nst}; st[sp++]=b0;
        while(sp){ Box b=st[--sp]; double v3=b.hx*b.hy*b.ht,t0=b.t-b.ht; if(t0<0)t0=0; double w0=0.5*(sin(t0)+cos(t0)); if(b.x-b.hx+w0>0.5*K+1e-12||b.y-b.hy+w0>0.5*K+1e-12){vol+=v3;continue;} double w[3]={0,0,0}; int kind; double lb=box_lb2(&b,w,&kind),ac=1e-11+(3e-15+2e-14*(b.hx+b.hy))/b.t; tot++; if(lb>=ac){vol+=v3;if(lb<low)low=lb;continue;}
          if((b.hx<1e-12&&b.hy<1e-12&&b.ht<1e-12)||pointv(b.x,b.y,b.t)<1e-11){bad++;if(bad<4)printf("  open box at x=%.12f y=%.12f theta=%.12f value %.3e\n",b.x,b.y,b.t,pointv(b.x,b.y,b.t));if(bad>50)break;continue;}
          double hv[3]={b.hx,b.hy,b.ht},hm=hv[0]>hv[1]?hv[0]:hv[1]; if(hv[2]>hm)hm=hv[2]; int bd=0; Box c1,c2; double best=-1e18;
          #define SPLIT(d) { c1=c2=b; if(d==0){c1.hx=c2.hx=b.hx/2;c1.x-=c1.hx;c2.x+=c2.hx;} else if(d==1){c1.hy=c2.hy=b.hy/2;c1.y-=c1.hy;c2.y+=c2.hy;} else {c1.ht=c2.ht=b.ht/2;c1.t-=c1.ht;c2.t+=c2.ht;} }
          for(int d=0;d<3;d++){ if(hv[d]*1024<hm)continue; double sc; if(kind==1)sc=w[d]; else { SPLIT(d); double ww[3]; int kk; double a=box_lb2(&c1,ww,&kk),r=box_lb2(&c2,ww,&kk); tot+=2; sc=(a<ac?a:ac)+(r<ac?r:ac); } if(sc>best){best=sc;bd=d;} }
          SPLIT(bd); if(sp+2>=cap){cap*=2;st=realloc(st,cap*sizeof(Box));} st[sp++]=c1;st[sp++]=c2; }
        free(st); }
      if(fabs(vol*8/tm-1)>1e-9){printf("  start cell (%d,%d): checked volume %.12f\n",i,j,vol*8/tm);bad++;} fflush(stdout); }
    printf("start column %d done: boxes %.3e, open %ld, %.0f s\n",i,(double)tot,bad,omp_get_wtime()-T0); fflush(stdout); }
  if(bad){printf("NG: %ld open\n",bad);return 1;} printf("ACCEPTED: s(%d^2-%d) = s(%d) = %d  (boxes %.3e, smallest accepted bound %.1e, %.0f s)\n",K,c,K*K-c,K,(double)tot,low,omp_get_wtime()-T0); return 0; }
