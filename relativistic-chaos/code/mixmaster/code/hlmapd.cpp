// Version non rigoureuse (double) de hlmap pour l'exploration : entrée "s u [niter]", sortie l'orbite réduite.
#include <iostream>
#include <sstream>
#include <cmath>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
int main(int argc,char**argv){
  cout.precision(17);
  double c = atof(argv[1]);
  double s3 = sqrt(3.);
  DMap f("par:s3;var:Sp,Sm,N1,N2,N3;fun:2*((N3-N2)^2-N1*(2*N1-N2-N3)),2*s3*(N3-N2)*(N1-N2-N3),4*Sp*N1,-2*(Sp+s3*Sm)*N2,-2*(Sp-s3*Sm)*N3;");
  f.setParameter("s3", s3);
  DOdeSolver solver(f, 20);
  DNonlinearSection sec("var:Sp,Sm,N1,N2,N3;fun:(N1-N2)*(N2-N3)*(N3-N1);");
  DPoincareMap pm(solver, sec, poincare::Both);
  pm.setMaxReturnTime(200.);
  DTimeMap tm(solver);
  string line;
  while(getline(cin,line)){
    istringstream is(line); double S,U; int nit=1; is>>S>>U; if(!(is>>nit)) nit=1;
    try{
    for(int it=0; it<nit; ++it){
      double n=exp(S), N1=c*exp(-2*S), Om=N1*N1-4*N1*n, R=sqrt(1-Om);
      DVector x(5); x[0]=R*U; x[1]=R*sqrt(1-U*U); x[2]=N1; x[3]=n; x[4]=n;
      double t0=1e-3; DVector x1 = tm(t0, x);
      double T; DVector y = pm(x1, T);
      double d[3]={fabs(y[3]-y[4]),fabs(y[2]-y[4]),fabs(y[2]-y[3])};
      int k=0; for(int m=1;m<3;++m) if(d[m]<d[k]) k=m;
      int i,j; if(k==0){i=1;j=2;} else if(k==1){i=0;j=2;} else {i=0;j=1;}
      double LS[3]={4*y[0],-2*y[0]-2*s3*y[1],-2*y[0]+2*s3*y[1]};
      double Spn=LS[k]/4, Smn=fabs((LS[j]-LS[i])/(4*s3));
      S = 0.5*(log(y[2+i])+log(y[2+j])); U = Spn/sqrt(Spn*Spn+Smn*Smn);
      cout<<S<<" "<<U<<" "<<T<<" "<<k<<"\n";
    }
    } catch(std::exception& e){ cout<<"ECHEC\n"; }
    cout<<"FIN"<<endl;
  }
}
