// Application de premier retour réduite par la symétrie D3, rigoureuse (C0), pour Bianchi IX Hořava–Lifshitz v=0.
// Variables (Sp,Sm,N1,N2,N3). Niveau : Sp^2+Sm^2+Omega=1, N1*N2*N3=c (c intervalle lu en argument).
// Section Pi : N2=N3, Sm>0, coordonnées (s,u) : N2=N3=e^s, N1=c e^{-2s}, Sp=R u, Sm=R sqrt(1-u^2), R=sqrt(1-Omega).
// Retour : premier zéro de g=(N1-N2)(N2-N3)(N3-N1) après un temps tau0, puis symétrie ramenant le plan atteint à Pi.
// Entrée : lignes "slo shi ulo uhi". Sortie : "OK s' u' T ploc" (intervalles) ou "ECHEC raison".
#include <iostream>
#include <sstream>
#include <string>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
int main(int argc,char**argv){
  cout.precision(17);
  interval c = interval(atof(argv[1]), atof(argv[2]));   // N1 N2 N3 (bornes données en double)
  int order = argc>3? atoi(argv[3]) : 20;
  double tau0d = argc>4? atof(argv[4]) : 0.002;
  interval s3 = sqrt(interval(3.));
  IMap f("par:s3;var:Sp,Sm,N1,N2,N3;fun:2*((N3-N2)^2-N1*(2*N1-N2-N3)),2*s3*(N3-N2)*(N1-N2-N3),4*Sp*N1,-2*(Sp+s3*Sm)*N2,-2*(Sp-s3*Sm)*N3;");
  f.setParameter("s3", s3);
  IOdeSolver solver(f, order);
  INonlinearSection sec("var:Sp,Sm,N1,N2,N3;fun:(N1-N2)*(N2-N3)*(N3-N1);");
  IPoincareMap pm(solver, sec, poincare::Both);
  pm.setMaxReturnTime(50.);
  ITimeMap tm(solver);
  string line;
  while(getline(cin,line)){
    if(line.empty()) continue;
    istringstream is(line); double a,b,p,q; is>>a>>b>>p>>q;
    interval S(a,b), U(p,q);
    try{
      interval n = exp(S), N1 = c*exp(-2.*S);
      interval Om = N1*N1 - 4.*N1*n;
      interval R2 = 1.-Om; if(!(R2>0.)) { cout<<"ECHEC R2"<<endl; continue; }
      interval R = sqrt(R2);
      interval V = 1.-U*U; if(!(V>0.)) { cout<<"ECHEC u"<<endl; continue; }
      IVector x(5); x[0]=R*U; x[1]=R*sqrt(V); x[2]=N1; x[3]=n; x[4]=n;
      C0Rect2Set set(x);
      interval tau0(tau0d);
      tm(tau0, set);
      IVector y0 = IVector(set);
      interval g0 = (y0[2]-y0[3])*(y0[3]-y0[4])*(y0[4]-y0[2]);
      if(g0.contains(0.)) { cout<<"ECHEC tau0"<<endl; continue; }
      interval T;
      IVector y = pm(set, T);
      interval d[3] = { y[3]-y[4], y[2]-y[4], y[2]-y[3] }; // d[k] : paire (i,j) sans k : k=0 ->(1,2), k=1->(0,2), k=2->(0,1)
      int k=-1, cnt=0;
      for(int m=0;m<3;++m) if(d[m].contains(0.)) { k=m; cnt++; }
      if(cnt!=1) { cout<<"ECHEC plan "<<cnt<<endl; continue; }
      int i,j; if(k==0){i=1;j=2;} else if(k==1){i=0;j=2;} else {i=0;j=1;}
      IVector LS(3); LS[0]=4.*y[0]; LS[1]=-2.*y[0]-2.*s3*y[1]; LS[2]=-2.*y[0]+2.*s3*y[1];
      interval Spn = LS[k]/4.;
      interval Smn = (LS[j]-LS[i])/(4.*s3);
      interval Ni=y[2+i], Nj=y[2+j], Nk=y[2+k];
      if(Smn.contains(0.)) { cout<<"ECHEC signe"<<endl; continue; }
      if(Smn<0.) { Smn=-Smn; }
      // coordonnées de sortie (intersection des formules équivalentes sur le niveau)
      interval sn = log(Ni); interval s2 = log(Nj); interval s1 = -0.5*log(Nk/c);
      if(!intersection(sn,s2,sn) || !intersection(sn,s1,sn)) { cout<<"ECHEC vide s"<<endl; continue; }
      interval nn=exp(sn), N1n=c*exp(-2.*sn); interval Rn=sqrt(1.-(N1n*N1n-4.*N1n*nn));
      interval un = Spn/Rn; interval u2 = Spn/sqrt(Spn*Spn+Smn*Smn);
      if(!intersection(un,u2,un)) { cout<<"ECHEC vide u"<<endl; continue; }
      cout<<"OK "<<sn.leftBound()<<" "<<sn.rightBound()<<" "<<un.leftBound()<<" "<<un.rightBound()<<" "<<T.leftBound()<<" "<<T.rightBound()<<" "<<k<<endl;
    } catch(std::exception& e){ string m=e.what(); for(char& ch:m) if(ch=='\n') ch=' '; cout<<"ECHEC exc "<<m.substr(0,80)<<endl; }
  }
}
