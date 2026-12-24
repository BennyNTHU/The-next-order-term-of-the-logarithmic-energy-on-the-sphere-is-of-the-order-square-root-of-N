/* Simulated annealing for patterns of grain boundaries as branched transport with
   coefficients in R/60deg: spanning trees of a mesh; edge e carries the flux A_e (misorientation of the wall, mod 60 deg); at every node
   (inflow) + (curvature mass) = outflow; cost sum_e L_e g(dist(A_e, 60 Z)), g = gamma(theta, psi = 0).  Because g is concave, an optimal
   flow can be taken loop-free, i.e. a spanning tree (total mass = multiple of 60 deg).
   Move: add a random non-tree edge (u,v), remove a random edge of the cycle; Metropolis.  Compiled by wall_tree.py.  Numerical, not a proof. */
#include <math.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define P60 1.0471975511965976
#define CD 0.022972037309241342
static int nt; static double dt_, *ta;           /* table of a(theta), uniform grid */
static inline double wrap(double a){ return a - P60*floor(a/P60 + 0.5); }
static inline double g_(double a){ a=fabs(a); if(a<1e-15) return 0; double x=a/dt_; int i=(int)x; if(i>nt-2)i=nt-2; double f=x-i;
  return CD*a*(-log(a)+ta[i]*(1-f)+ta[i+1]*f); }
double gfun(double a,int n,double d,double*t){nt=n;dt_=d;ta=t;return g_(wrap(a));}
typedef struct{uint64_t s;}R; static inline double rnd(R*r){ uint64_t z=(r->s+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; z^=z>>31; return (z>>11)*0x1.0p-53; }

/* recompute depth and fluxes from the parent array; returns the cost */
static double rebuild(int nv,const double*m,int*par,const double*L,int*dep,double*A,int*ord,int*tmp){
  for(int i=0;i<nv;i++) dep[i]=-1;

  for(int i=0;i<nv;i++){ int k=0,x=i; while(dep[x]<0 && par[x]>=0){tmp[k++]=x;x=par[x];} if(dep[x]<0) dep[x]=0; int d=dep[x]; while(k--) dep[tmp[k]]=++d; }
  int md=0; for(int i=0;i<nv;i++) if(dep[i]>md) md=dep[i];
  int*c=calloc(md+2,sizeof(int)); for(int i=0;i<nv;i++) c[md-dep[i]+1]++; for(int d=0;d<=md;d++) c[d+1]+=c[d];
  for(int i=0;i<nv;i++) ord[c[md-dep[i]]++]=i;
  free(c);
  for(int i=0;i<nv;i++) A[i]=m[i];
  double E=0; for(int k=0;k<nv;k++){int i=ord[k]; if(par[i]>=0){A[par[i]]+=A[i];A[i]=wrap(A[i]);E+=L[i]*g_(A[i]);}} return E; }

/* anneal: nv nodes, ne edges (eu,ev,el), masses m, par in/out, plen = length of the parent edge (in/out), wf = weight multiplier included in el */
double anneal(int nv,int ne,const int*eu,const int*ev,const double*el,const double*m,int*par,double*plen,double*A,
              double T0,double T1,int64_t nmoves,uint64_t seed,int n,double d,double*t){
  nt=n;dt_=d;ta=t; R r={seed*7919+13};
  int*dep=malloc(nv*sizeof(int)),*ord=malloc(nv*sizeof(int)),*tmp=malloc(nv*sizeof(int)),*pu=malloc(nv*sizeof(int)),*pv=malloc(nv*sizeof(int));
  int*bp=malloc(nv*sizeof(int)); double*bl=malloc(nv*sizeof(double));
  double E=rebuild(nv,m,par,plen,dep,A,ord,tmp),Eb=E; memcpy(bp,par,nv*sizeof(int)); memcpy(bl,plen,nv*sizeof(double));
  double T=T0; int64_t chunk=nmoves/2000+1;
  for(int64_t it=0;it<nmoves;it++){
    if(it%chunk==0){ double x=(double)it/nmoves; T=T0*pow(T1/T0,x); E=rebuild(nv,m,par,plen,dep,A,ord,tmp);
      if(E<Eb-1e-13){Eb=E;memcpy(bp,par,nv*sizeof(int));memcpy(bl,plen,nv*sizeof(double));} }
    int e=(int)(rnd(&r)*ne),u=eu[e],v=ev[e]; if(par[u]==v||par[v]==u) continue;
    int nu=0,nw=0,x=u,y=v;                                   /* paths to the lowest common ancestor (use parent chains, depth maintained lazily) */
    while(x!=y){ if(dep[x]>=dep[y]){pu[nu++]=x;x=par[x];} else {pv[nw++]=y;y=par[y];} }
    int nc=nu+nw,k; double q=rnd(&r);                        /* removed edge: half of the time next to u or v, else uniform on the cycle */
    if(q<0.6){ if(nu==0) k=nu; else if(nw==0) k=0; else k=(q<0.3)?0:nu; } else k=(int)(rnd(&r)*nc);
    if(k>=nc) k=nc-1;
    double s; /* flux s added on (u->v): path from u upward loses s, path from v upward gains s */
    if(k<nu) s=A[pu[k]]; else s=-A[pv[k-nu]];
    double dE=el[e]*g_(wrap(s)); 
    for(int i=0;i<nu;i++){int w=pu[i]; dE+=plen[w]*((i==k?0:g_(wrap(A[w]-s)))-g_(A[w]));}
    for(int i=0;i<nw;i++){int w=pv[i]; dE+=plen[w]*((i+nu==k?0:g_(wrap(A[w]+s)))-g_(A[w]));}
    if(dE>0 && rnd(&r)>=exp(-dE/T)) continue;
    E+=dE;
    for(int i=0;i<nu;i++) A[pu[i]]=wrap(A[pu[i]]-s);
    for(int i=0;i<nw;i++) A[pv[i]]=wrap(A[pv[i]]+s);
    /* re-hang: if removed edge on u side: reverse u..pu[k], u's parent becomes v */
    int side=k<nu, kk=side?k:k-nu; int*P=side?pu:pv; int a=side?u:v,b=side?v:u; double fl=side?s:-s;
    double pl=el[e]; int np=b; double nf=wrap(fl);
    for(int i=0;i<=kk;i++){ int w=P[i]; double ol=plen[w],of=A[w]; par[w]=np; plen[w]=pl; A[w]=nf; np=w; pl=ol; nf=wrap(-of); }
    (void)a;
    /* depths of the moved subtree change; recompute depths of all nodes lazily: cheap BFS replaced by marking.  We keep exact depths by a
       full recomputation restricted to the moved subtree through child scan is expensive, so depth is recomputed by pointer walking: */
    {   /* the moved subtree is rooted at (side?u:v); all nodes whose path meets it need new depths: use stamp walk */
      static __thread int *stk=0; static __thread int cap=0; if(cap<nv){free(stk);stk=malloc(nv*sizeof(int));cap=nv;}
      extern void redepth(int,int*,int*,int,int*); redepth(nv,par,dep,side?u:v,stk); }
  }
  E=rebuild(nv,m,par,plen,dep,A,ord,tmp); if(E>Eb){memcpy(par,bp,nv*sizeof(int));memcpy(plen,bl,nv*sizeof(double));E=rebuild(nv,m,par,plen,dep,A,ord,tmp);}
  free(dep);free(ord);free(tmp);free(pu);free(pv);free(bp);free(bl); return E; }

/* children via the mesh adjacency (set once) */
static __thread const int *adjp=0,*adj=0;
void set_adj(const int*p,const int*a){adjp=p;adj=a;}
void redepth(int nv,int*par,int*dep,int root,int*stk){ (void)nv; int n=0; stk[n++]=root; while(n){int x=stk[--n]; dep[x]=dep[par[x]]+1; for(int k=adjp[x];k<adjp[x+1];k++){int c=adj[k]; if(par[c]==x) stk[n++]=c;}} }

/* ------------------------------------------------------------------------------------------------------------------------------
   Same annealing with the inclination:  cost L_e g0(theta) [1 + b(theta)(w(psi) - 1)], w = cos psi + sin psi/sqrt3, psi = angle (mod 60, folded to
   [0,30]) between the wall normal and the nearest row of the MEAN lattice.  The mesh is a triangulation of the sphere; every triangle t has a
   lattice angle al[t] (relative to a frame); across an edge e = (u<v), left triangle LR[2e], right LR[2e+1], frame-to-normal angles be:
   psi_L = be[2e] - al[L], psi_R = be[2e+1] - al[R], jump psi_L - psi_R = flux from u to v; psi = psi_R + jump/2.  A cycle move by s rotates all
   lattices on one side of the cycle by s: the smaller side is found by two simultaneous flood fills. */
static const double *tb_; static inline double bt(double a){a=fabs(a);double x=a/dt_;int i=(int)x;if(i>nt-2)i=nt-2;double f=x-i;return tb_[i]*(1-f)+tb_[i+1]*f;}
static inline double ww(double p){p=fabs(wrap(p));return cos(p)+sin(p)*0.57735026918962576-1.0;}
static inline double cst(double L,double th,double psi){double a=fabs(wrap(th));return L*g_(a)*(1+bt(a)*ww(psi));}
typedef struct{int*T;double*D;}V2;
static double full(int nv,const int*pe,const int*par,const int*eu,const double*L,const double*A,const int*LR,const double*be,const double*al,double*psi){
  double E=0; for(int i=0;i<nv;i++) if(par[i]>=0){int e=pe[i]; double j=(eu[e]==i)?A[i]:-A[i]; psi[e]=be[2*e+1]-al[LR[2*e+1]]+0.5*wrap(j); E+=cst(L[e],A[i],psi[e]);} return E;}
/* al from the tree by flood across non-tree edges */
static void setal(int ntri,int ne,const char*tr,const int*LR,const double*be,const int*te,double*al,double al0,int*stk){
  char*s=calloc(ntri,1); int n=0; stk[n++]=0; s[0]=1; al[0]=al0; (void)ne;
  while(n){int t=stk[--n]; for(int k=0;k<3;k++){int e=te[3*t+k]; if(tr[e]) continue; int sd=(LR[2*e]==t)?0:1,t2=LR[2*e+1-sd]; if(s[t2]) continue; s[t2]=1; al[t2]=al[t]-be[2*e+sd]+be[2*e+1-sd]; stk[n++]=t2;}}
  free(s);}
double anneal_psi(int nv,int ne,int ntri,const int*eu,const int*ev,const double*L,const double*m,const int*LR,const double*be,const int*te,
              const int*adjp_,const int*adj_,const int*adje,int*par,int*pe,double*A,double*al,double T0,double T1,int64_t nmoves,uint64_t seed,
              int n,double d,double*t,double*tb,int64_t*stat){
  nt=n;dt_=d;ta=t;tb_=tb; set_adj(adjp_,adj_); (void)adje; R r={seed*7919+13};
  int*dep=malloc(nv*4),*ord=malloc(nv*4),*tmp=malloc((nv+ntri)*4),*pu=malloc(nv*4),*pv=malloc(nv*4),*bp=malloc(nv*4),*bpe=malloc(nv*4),*stk=malloc(nv*4);
  int*mk=calloc(ne,4),*mt=calloc(ntri,4),*Q[2]={malloc(ntri*4),malloc(ntri*4)}; int st=0; char*tr=calloc(ne,1);
  double*psi=calloc(ne,8),*pl=calloc(nv,8),bal=0; const double S=1e300; (void)S;
  for(int i=0;i<nv;i++) if(par[i]>=0){tr[pe[i]]=1;pl[i]=L[pe[i]];}
  double al0=al[0]; rebuild(nv,m,par,pl,dep,A,ord,tmp); setal(ntri,ne,tr,LR,be,te,al,al0,tmp);
  double E=full(nv,pe,par,eu,L,A,LR,be,al,psi),Eb=E; memcpy(bp,par,nv*4);memcpy(bpe,pe,nv*4);bal=al[0];
  double T=T0; int64_t chunk=nmoves/4000+1,acc=0,flood=0;
  for(int64_t it=0;it<nmoves;it++){
    if(it%chunk==0){ T=T0*pow(T1/T0,(double)it/nmoves); for(int i=0;i<nv;i++) if(par[i]>=0) pl[i]=L[pe[i]];
      rebuild(nv,m,par,pl,dep,A,ord,tmp); al0=al[0]; setal(ntri,ne,tr,LR,be,te,al,al0,tmp);
      E=full(nv,pe,par,eu,L,A,LR,be,al,psi);
      double da=(rnd(&r)-0.5)*0.1*(it%(8*chunk)==0?10:1); double E2=0; for(int i=0;i<nv;i++) if(par[i]>=0) E2+=cst(L[pe[i]],A[i],psi[pe[i]]-da);   /* global rotation */
      if(E2<E||rnd(&r)<exp(-(E2-E)/T)){for(int k=0;k<ntri;k++) al[k]+=da; E=full(nv,pe,par,eu,L,A,LR,be,al,psi);}
      if(E<Eb-1e-13){Eb=E;memcpy(bp,par,nv*4);memcpy(bpe,pe,nv*4);bal=al[0];} }
    int e=(int)(rnd(&r)*ne); if(tr[e]) continue; int u=eu[e],v=ev[e];
    int nu=0,nw=0,x=u,y=v; while(x!=y){ if(dep[x]>=dep[y]){pu[nu++]=x;x=par[x];} else {pv[nw++]=y;y=par[y];} }
    int nc=nu+nw,k; double q=rnd(&r); if(q<0.6){ if(nu==0) k=nu; else if(nw==0) k=0; else k=(q<0.3)?0:nu; } else k=(int)(rnd(&r)*nc); if(k>=nc) k=nc-1;
    double s=wrap(k<nu?A[pu[k]]:-A[pv[k-nu]]); double thr=-T*log(rnd(&r)+1e-300);
    /* new edge: before the move the two lattices agree across e */
    double pe0=be[2*e+1]-al[LR[2*e+1]]; double dE=cst(L[e],s,pe0);
    for(int i=0;i<nu;i++){int w=pu[i]; dE+=(i==k?0:cst(pl[w],A[w]-s,psi[pe[w]]))-cst(pl[w],A[w],psi[pe[w]]);}
    for(int i=0;i<nw;i++){int w=pv[i]; dE+=(i+nu==k?0:cst(pl[w],A[w]+s,psi[pe[w]]))-cst(pl[w],A[w],psi[pe[w]]);}
    if(dE>thr) continue;
    /* flood fills on both sides of the cycle */
    st++; mk[e]=st; for(int i=0;i<nu;i++) mk[pe[pu[i]]]=st; for(int i=0;i<nw;i++) mk[pe[pv[i]]]=st;
    int nq[2]={1,1},hd[2]={0,0}; Q[0][0]=LR[2*e];Q[1][0]=LR[2*e+1]; mt[LR[2*e]]=2*st; mt[LR[2*e+1]]=2*st+1; int side;
    for(;;){ int done=-1; for(int c=0;c<2;c++){ if(hd[c]==nq[c]){done=c;break;} int t1=Q[c][hd[c]++]; for(int z=0;z<3;z++){int e1=te[3*t1+z]; if(mk[e1]==st) continue; int t2=LR[2*e1]==t1?LR[2*e1+1]:LR[2*e1]; if(mt[t2]==2*st+c) continue; mt[t2]=2*st+c; Q[c][nq[c]++]=t2;}} if(done>=0){side=done;break;} }
    flood+=nq[side]; double dal=side==0?-s:s;    /* left lattices -s, or right lattices +s */
    /* exact energy change: undo the preliminary one, recompute cycle and interior edges */
    double dF=0; for(int z=0;z<nq[side];z++) al[Q[side][z]]+=dal;
    for(int z=0;z<nq[side];z++){int t1=Q[side][z]; for(int c=0;c<3;c++){int e1=te[3*t1+c]; if(mk[e1]==st||!tr[e1]||LR[2*e1]!=t1) continue; int w=(par[eu[e1]]==ev[e1]&&pe[eu[e1]]==e1)?eu[e1]:ev[e1]; dF+=cst(L[e1],A[w],psi[e1]-dal)-cst(L[e1],A[w],psi[e1]);}}
#define NP(E1,J) (be[2*(E1)+1]-al[LR[2*(E1)+1]]+0.5*wrap(J))
    dF+=cst(L[e],s,NP(e,s));
    for(int i=0;i<nu;i++){int w=pu[i],e1=pe[w]; double f=A[w]-s; dF+=(i==k?0:cst(L[e1],f,NP(e1,eu[e1]==w?f:-f)))-cst(L[e1],A[w],psi[e1]);}
    for(int i=0;i<nw;i++){int w=pv[i],e1=pe[w]; double f=A[w]+s; dF+=(i+nu==k?0:cst(L[e1],f,NP(e1,eu[e1]==w?f:-f)))-cst(L[e1],A[w],psi[e1]);}
    if(dF>thr){ for(int z=0;z<nq[side];z++) al[Q[side][z]]-=dal; continue; }
    E+=dF; acc++;
    for(int z=0;z<nq[side];z++){int t1=Q[side][z]; for(int c=0;c<3;c++){int e1=te[3*t1+c]; if(mk[e1]!=st&&tr[e1]&&LR[2*e1]==t1) psi[e1]-=dal;}}
    for(int i=0;i<nu;i++) A[pu[i]]=wrap(A[pu[i]]-s);
    for(int i=0;i<nw;i++) A[pv[i]]=wrap(A[pv[i]]+s);
    for(int i=0;i<nu;i++){int w=pu[i],e1=pe[w];psi[e1]=NP(e1,eu[e1]==w?A[w]:-A[w]);} for(int i=0;i<nw;i++){int w=pv[i],e1=pe[w];psi[e1]=NP(e1,eu[e1]==w?A[w]:-A[w]);}
    psi[e]=NP(e,s);
    int sd=k<nu,kk=sd?k:k-nu; int*P=sd?pu:pv; int np=sd?v:u,ie=e; double nf=sd?s:-s; tr[e]=1; tr[pe[P[kk]]]=0;
    for(int i=0;i<=kk;i++){ int w=P[i]; int oe=pe[w]; double of=A[w]; par[w]=np; pe[w]=ie; pl[w]=L[ie]; A[w]=nf; np=w; ie=oe; nf=wrap(-of); }
    redepth(nv,par,dep,sd?u:v,stk);
  }
  for(int i=0;i<nv;i++) if(par[i]>=0) pl[i]=L[pe[i]];
  rebuild(nv,m,par,pl,dep,A,ord,tmp); setal(ntri,ne,tr,LR,be,te,al,al[0],tmp); E=full(nv,pe,par,eu,L,A,LR,be,al,psi);
  if(E>Eb){ memcpy(par,bp,nv*4);memcpy(pe,bpe,nv*4); memset(tr,0,ne); for(int i=0;i<nv;i++) if(par[i]>=0){tr[pe[i]]=1;pl[i]=L[pe[i]];}
    rebuild(nv,m,par,pl,dep,A,ord,tmp); setal(ntri,ne,tr,LR,be,te,al,bal,tmp); E=full(nv,pe,par,eu,L,A,LR,be,al,psi);}
  stat[0]=acc; stat[1]=flood;
  free(dep);free(ord);free(tmp);free(pu);free(pv);free(bp);free(bpe);free(stk);free(mk);free(mt);free(Q[0]);free(Q[1]);free(tr);free(psi);free(pl); return E; }
