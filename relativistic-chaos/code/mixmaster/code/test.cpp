#include <iostream>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
int main(){
  cout.precision(16);
  IMap f("par:s3;var:Sp,Sm,N1,N2,N3;fun:2*((N3-N2)^2-N1*(2*N1-N2-N3)),2*s3*(N3-N2)*(N1-N2-N3),4*Sp*N1,-2*(Sp+s3*Sm)*N2,-2*(Sp-s3*Sm)*N3;");
  f.setParameter("s3", sqrt(interval(3.)));
  IOdeSolver solver(f,20); ITimeMap tm(solver);
  IVector x(5); x[0]=0.3; x[1]=0.2; x[2]=1.; x[3]=1.; x[4]=1.;
  C0Rect2Set s(x);
  IVector y=tm(interval(1.),s);
  cout<<y<<endl;
}
