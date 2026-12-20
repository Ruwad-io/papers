// Vérification rigoureuse (CAPD, C0) des relations de recouvrement pour l'application de retour réduite
// du Bianchi IX de Hořava–Lifshitz à v=0, sur le niveau N1 N2 N3 = c, Sp^2+Sm^2+Omega = 1.
//
// Section Pi = {N2 = N3, Sm > 0}, coordonnées (s,u) : N2=N3=e^s, N1=c e^{-2s}, Sp=R u, Sm=R sqrt(1-u^2),
// R = sqrt(1-Omega), Omega = N1^2-4 N1 e^s. Application réduite P : premier passage par l'un des trois plans
// N_i = N_j, puis élément de D3 ramenant ce plan sur Pi (u ne dépend pas du signe de Sm, s = moyenne des log).
// P^k = k-ième passage (le départ de Pi au temps 0 n'est pas compté), suivi de la symétrie du dernier plan :
// la réduction commute avec la symétrie, donc on suit l'orbite en dimension 5 et on ne symétrise qu'à la fin.
//
// Comptage rigoureux des passages : à chaque pas, enclosure E du pas ; au plus un écart d_m = N_i - N_j peut
// contenir 0 sur E, et alors sa dérivée d_m' doit être de signe strict sur E (traversée unique pour chaque point).
// Le k-ième passage : application de Poincaré CAPD vers le plan affine d_m = 0 depuis l'ensemble du pas
// précédent (encore d'un seul côté), et en parallèle on vérifie, pas à pas jusqu'à traversée complète, que
// seul d_m s'annule et que d_m' garde son signe.
//
// Entrée (stdin) : ligne 1 : "zs0 zs1 B00 B01 B10 B11" (h-ensemble source : point = z + B (x,y), (x,y) in [-1,1]^2)
//                  ligne 2 : "zt0 zt1 C00 C01 C10 C11" (h-ensemble cible, mêmes conventions)
//                  puis des lignes "x1 x2 y1 y2" (boîtes en coordonnées normalisées de la source).
// Sortie : une ligne par boîte : "OK x'lo x'hi y'lo y'hi" (coordonnées normalisées de la cible) ou "ECHEC raison".
// Arguments : c_num c_den k [ordre]   (c = c_num/c_den, rationnel exact en intervalles)
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include "capd/capdlib.h"
using namespace capd; using namespace std;

static interval S3;
static const int PI_[3] = {1,0,0}, PJ_[3] = {2,2,1};   // plan m : paire (i,j) des indices de N (0..2)

string psiFormula(int m){
  // sorties : coordonnées (s,u) de l'image ramenée sur Pi, puis passage en coordonnées normalisées de la cible
  string LS[3] = {"(4*Sp)", "(-2*Sp-2*s3*Sm)", "(-2*Sp+2*s3*Sm)"};
  string Nn[3] = {"N1","N2","N3"};
  int i = PI_[m], j = PJ_[m];
  string Spn = "(" + LS[m] + "/4)";
  string Smn = "((" + LS[j] + "-" + LS[i] + ")/(4*s3))";
  string S = "((log(" + Nn[i] + ")+log(" + Nn[j] + "))/2)";
  string U = "(" + Spn + "/sqrt(" + Spn + "^2+" + Smn + "^2))";
  return "par:s3,a11,a12,a21,a22,z1,z2;var:Sp,Sm,N1,N2,N3;fun:a11*(" + S + "-z1)+a12*(" + U + "-z2),a21*(" + S + "-z1)+a22*(" + U + "-z2);";
}

int main(int argc, char** argv){
  cout.precision(17);
  // c = cnum/cden (entiers), ou bien argv[1] = "D<p>" et argv[2] = q : Delta = p/q, c = (Delta/3)^(3/2), encadre en intervalles
  interval c;
  if(argv[1][0]=='D'){ interval D = interval(atof(argv[1]+1))/interval(atof(argv[2])); interval r = D/interval(3.); c = r*sqrt(r); }
  else c = interval(atof(argv[1]))/interval(atof(argv[2]));
  int K = atoi(argv[3]);
  int order = argc > 4 ? atoi(argv[4]) : 20;
  S3 = sqrt(interval(3.));
  const char* FS = "par:s3;var:Sp,Sm,N1,N2,N3;fun:2*((N3-N2)^2-N1*(2*N1-N2-N3)),2*s3*(N3-N2)*(N1-N2-N3),4*Sp*N1,-2*(Sp+s3*Sm)*N2,-2*(Sp-s3*Sm)*N3;";
  IMap f(FS); f.setParameter("s3", S3);
  DMap fd(FS); fd.setParameter("s3", sqrt(3.));
  IOdeSolver solver(f, order);
  DOdeSolver dsolver(fd, order);
  IMap phi("par:c;var:s,u;fun:sqrt(1-(c^2*exp(-4*s)-4*c*exp(-s)))*u,sqrt(1-(c^2*exp(-4*s)-4*c*exp(-s)))*sqrt(1-u^2),c*exp(-2*s),exp(s),exp(s);");
  phi.setParameter("c", c);
  // h-ensembles
  double zs[2], Bs[2][2], zt[2], Bt[2][2];
  { string l; getline(cin,l); istringstream is(l); is>>zs[0]>>zs[1]>>Bs[0][0]>>Bs[0][1]>>Bs[1][0]>>Bs[1][1]; }
  { string l; getline(cin,l); istringstream is(l); is>>zt[0]>>zt[1]>>Bt[0][0]>>Bt[0][1]>>Bt[1][0]>>Bt[1][1]; }
  IMatrix IBt(2,2); for(int a=0;a<2;++a) for(int b=0;b<2;++b) IBt[a][b]=Bt[a][b];
  interval det = IBt[0][0]*IBt[1][1]-IBt[0][1]*IBt[1][0];
  IMatrix Binv(2,2); Binv[0][0]=IBt[1][1]/det; Binv[0][1]=-IBt[0][1]/det; Binv[1][0]=-IBt[1][0]/det; Binv[1][1]=IBt[0][0]/det;
  vector<IMap*> psi(3); vector<DMap*> psid(3);
  for(int m=0;m<3;++m){
    psi[m] = new IMap(psiFormula(m)); psid[m] = new DMap(psiFormula(m));
    psi[m]->setParameter("s3",S3); psid[m]->setParameter("s3",sqrt(3.));
    const char* nm[4]={"a11","a12","a21","a22"};
    for(int a=0;a<4;++a){ psi[m]->setParameter(nm[a], Binv[a/2][a%2]); psid[m]->setParameter(nm[a], Binv[a/2][a%2].mid().leftBound()); }
    psi[m]->setParameter("z1", interval(zt[0])); psi[m]->setParameter("z2", interval(zt[1]));
    psid[m]->setParameter("z1", zt[0]); psid[m]->setParameter("z2", zt[1]);
  }
  auto dvals = [&](const IVector& X, interval* d){ d[0]=X[3]-X[4]; d[1]=X[2]-X[4]; d[2]=X[2]-X[3]; };
  auto dders = [&](const IVector& X, interval* dd){ IVector F=f(X); dd[0]=F[3]-F[4]; dd[1]=F[2]-F[4]; dd[2]=F[2]-F[3]; };

  string line;
  while(getline(cin,line)){
    if(line.empty()) continue;
    istringstream is(line); double x1,x2,y1,y2; is>>x1>>x2>>y1>>y2;
    try{
      // ensemble initial affine : phi(zhat) + Dphi(Z) B diag(r) [-1,1]^2
      double xm=0.5*(x1+x2), ym=0.5*(y1+y2), hx=0.5*(x2-x1), hy=0.5*(y2-y1);
      if(xm-hx!=x1 || xm+hx!=x2 || ym-hy!=y1 || ym+hy!=y2) throw runtime_error("milieu inexact (boite non dyadique)");
      IVector zh(2), Z(2);
      for(int a=0;a<2;++a){
        zh[a] = interval(zs[a]) + interval(Bs[a][0])*interval(xm) + interval(Bs[a][1])*interval(ym);
        Z[a]  = interval(zs[a]) + interval(Bs[a][0])*interval(x1,x2) + interval(Bs[a][1])*interval(y1,y2);
      }
      IVector p0 = phi(zh);
      IMatrix DZ = phi[Z];             // 5x2
      IMatrix Dm = phi[IVector(midVector(zh))];
      IMatrix BB(2,2); BB[0][0]=interval(Bs[0][0])*hx; BB[0][1]=interval(Bs[0][1])*hy; BB[1][0]=interval(Bs[1][0])*hx; BB[1][1]=interval(Bs[1][1])*hy;
      IMatrix MZ = DZ*BB, Mm = Dm*BB;
      IMatrix C(5,5); IVector r0(5); IVector x(5);
      for(int a=0;a<5;++a){ for(int b=0;b<2;++b) C[a][b]=interval(Mm[a][b].mid().leftBound()); }
      r0[0]=interval(-1.,1.); r0[1]=interval(-1.,1.);
      for(int a=0;a<5;++a){ x[a] = p0[a] + (MZ[a][0]-C[a][0])*interval(-1.,1.) + (MZ[a][1]-C[a][1])*interval(-1.,1.); }
      IVector xc(5); IVector xr(5); for(int a=0;a<5;++a){ xc[a]=interval(x[a].mid().leftBound()); xr[a]=x[a]-xc[a]; }
      C0Rect2Set s(xc, C, r0, xr);
      // états des plans
      int sgn[3]; bool crossing[3]={false,false,false}; int dir[3]={0,0,0};
      { interval d[3]; dvals(IVector(s), d);
        for(int m=1;m<3;++m){ if(d[m]>0.) sgn[m]=1; else if(d[m]<0.) sgn[m]=-1; else throw runtime_error("depart sur deux plans"); }
        sgn[0]=1; crossing[0]=true; dir[0]=-1; }   // départ de Pi : N2-N3 décroît (Sm>0)
      bool departing=true; int count=0; interval t=0.; double hmax=0.05; int nsteps=0; string fail; bool done=false;
      IVector result(5);
      while(!done){
        if(++nsteps>200000){ fail="trop de pas"; break; }
        C0Rect2Set sPrev = s; IVector X = IVector(s);
        solver.setMaxStep(hmax);
        s.move(solver);
        interval h = solver.getStep();
        IVector E = solver.enclosure(t, X);
        interval d[3], dd[3]; dvals(E,d); dders(E,dd);
        int nz=0, mz=-1; for(int m=0;m<3;++m) if(d[m].contains(0.)) { nz++; mz=m; }
        bool bad=false;
        if(nz>1) bad=true;
        if(nz==1 && dd[mz].contains(0.)) bad=true;
        if(bad){ if(hmax>1e-6){ s=sPrev; hmax*=0.25; continue; } fail = nz>1? "deux plans" : "derivee indeterminee"; break; }
        int newdir = 0; if(nz==1) newdir = dd[mz]>0. ? 1 : -1;
        if(nz==1 && !crossing[mz]){
          if(newdir != -sgn[mz]){ fail="sens incoherent"; break; }
          if(count==K-1){
            // k-ième passage : Poincaré vers le plan mz depuis sPrev
            int m=mz, i=PI_[m], j=PJ_[m];
            IVector nrm(5); nrm[2+i]=1.; nrm[2+j]=-1.; IVector xs(5);
            IAffineSection sec(xs, nrm);
            IPoincareMap pm(solver, sec, newdir>0 ? poincare::MinusPlus : poincare::PlusMinus);
            pm.setMaxReturnTime(5.);
            // point d'image approché (non rigoureux) pour les coordonnées locales
            C0Rect2Set sB = sPrev; interval TB;
            IVector yb = pm(sB, TB);
            DVector yh(5); for(int a=0;a<5;++a) yh[a]=yb[a].mid().leftBound();
            // A = inverse de [V K], V pseudo-inverse de J = Dpsi(yh) (2x5), K noyau de J
            DMatrix J = (*psid[m])[yh];
            // noyau : 3 vecteurs orthogonaux aux lignes de J (Gram-Schmidt sur la base canonique)
            vector<DVector> rows; for(int a=0;a<2;++a){ DVector rr(5); for(int b=0;b<5;++b) rr[b]=J[a][b]; rows.push_back(rr); }
            vector<DVector> ortho;
            for(auto rr: rows){ for(auto& o: ortho) rr -= (rr*o)*o; rr/= sqrt(rr*rr); ortho.push_back(rr); }
            vector<DVector> ker;
            for(int b=0;b<5 && ker.size()<3;++b){ DVector e(5); e[b]=1.; for(auto& o: ortho) e -= (e*o)*o; for(auto& o: ker) e -= (e*o)*o; double nn=sqrt(e*e); if(nn>0.3){ e/=nn; ker.push_back(e);} }
            // V = J^T (J J^T)^{-1}
            DMatrix JJt(2,2); for(int a=0;a<2;++a) for(int b=0;b<2;++b){ double sm=0; for(int q=0;q<5;++q) sm+=J[a][q]*J[b][q]; JJt[a][b]=sm; }
            double dt_=JJt[0][0]*JJt[1][1]-JJt[0][1]*JJt[1][0];
            DMatrix Ji(2,2); Ji[0][0]=JJt[1][1]/dt_; Ji[0][1]=-JJt[0][1]/dt_; Ji[1][0]=-JJt[1][0]/dt_; Ji[1][1]=JJt[0][0]/dt_;
            IMatrix Ainv(5,5);
            for(int a=0;a<5;++a){ for(int b=0;b<2;++b){ double v=0; for(int q=0;q<2;++q) v+=J[q][a]*Ji[q][b]; Ainv[a][b]=v; } for(int b=0;b<3;++b) Ainv[a][2+b]=ker[b][a]; }
            IMatrix A = capd::matrixAlgorithms::gaussInverseMatrix(Ainv);
            IVector Yh(5); for(int a=0;a<5;++a) Yh[a]=yh[a];
            C0Rect2Set sP = sPrev;
            interval T;
            IVector w = pm(sP, Yh, A, T);
            IVector Dl = Ainv*w; IVector Y = Yh + Dl; for(int a=0;a<5;++a){ Y[a] = intervalHull(Y[a], Yh[a]); }
            // vérifie que l'image est bien sur le plan m et loin des deux autres
            interval dY[3]; dvals(Y,dY);
            for(int q=0;q<3;++q) if(q!=m && dY[q].contains(0.)) throw runtime_error("image pres d'un autre plan");
            IVector pv = (*psi[m])(Yh);
            IMatrix G = (*psi[m])[Y] * Ainv;   // 2x5
            if(getenv("DBG")) cerr<<"m="<<m<<" yh="<<yh<<" w="<<w<<" pv="<<pv<<" Y="<<Y<<endl;
            result = IVector(2); for(int a=0;a<2;++a){ result[a]=pv[a]; for(int b=0;b<5;++b) result[a]+=G[a][b]*w[b]; }
            // contrôle du passage complet, pas à pas, depuis sPrev : seul d_m s'annule, d_m' de signe fixe
            C0Rect2Set sc = sPrev; interval tc = t; double hc = hmax; int nc=0; bool okc=false;
            while(nc<100000){
              ++nc; IVector Xc = IVector(sc); C0Rect2Set scPrev = sc;
              solver.setMaxStep(hc); sc.move(solver); interval hh=solver.getStep(); IVector Ec = solver.enclosure(tc, Xc); 
              interval dc[3], ddc[3]; dvals(Ec,dc); dders(Ec,ddc);
              bool bb=false; for(int q=0;q<3;++q) if(q!=m && dc[q].contains(0.)) bb=true;
              if(dc[m].contains(0.) && ddc[m].contains(0.)) bb=true;
              if(dc[m].contains(0.) && !(newdir>0 ? ddc[m]>0. : ddc[m]<0.)) bb=true;
              if(bb){ if(hc>1e-6){ sc=scPrev; hc*=0.25; --nc; continue; } break; }
              tc += hh;
              interval de[3]; dvals(IVector(sc),de);
              if(newdir>0 ? de[m]>0. : de[m]<0.) { okc=true; break; }
            }
            if(!okc) throw runtime_error("controle du passage final");
            { interval tlo = sPrev.getCurrentTime(), thi = sc.getCurrentTime();
              if(!(T.leftBound() >= tlo.rightBound() && T.rightBound() <= thi.leftBound()) || !(TB.leftBound() >= tlo.rightBound() && TB.rightBound() <= thi.leftBound()))
                throw runtime_error("temps de retour hors de la fenetre de passage"); }
            done=true; break;
          }
          crossing[mz]=true; dir[mz]=newdir;
        } else if(nz==1 && crossing[mz]){
          if(newdir!=dir[mz]){ fail="changement de sens"; break; }
        } else if(nz==0){
          for(int m=0;m<3;++m) if(crossing[m]){ /* ensemble passé entièrement : géré ci-dessous */ }
        }
        t += h;
        // fin de traversée ?
        interval de[3]; dvals(IVector(s),de);
        for(int m=0;m<3;++m) if(crossing[m]){
          if((dir[m]>0 && de[m]>0.) || (dir[m]<0 && de[m]<0.)){
            crossing[m]=false; sgn[m]=dir[m];
            if(departing && m==0) departing=false; else count++;
          } else if(nz==0){ fail="traversee sans zero"; break; }
        }
        if(!fail.empty()) break;
        if(nsteps%50==0 && hmax<0.05) hmax=std::min(0.05,hmax*2);
        if(t.leftBound()>60.){ fail="temps"; break; }
      }
      if(!done){ cout<<"ECHEC "<<fail<<endl; continue; }
      cout<<"OK "<<result[0].leftBound()<<" "<<result[0].rightBound()<<" "<<result[1].leftBound()<<" "<<result[1].rightBound()<<endl;
    } catch(std::exception& e){ string mm=e.what(); for(char& ch:mm) if(ch=='\n') ch=' '; cout<<"ECHEC exc "<<mm.substr(0,100)<<endl; }
  }
}
