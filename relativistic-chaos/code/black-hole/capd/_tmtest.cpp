#include <iostream>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
int main(int argc,char*argv[]){
  cout.precision(6);
  double s = atof(argv[1]); int order = atoi(argv[2]);
  IMap vf("par:L,B,E2;var:r,th,pr,pth;fun:(1-2/r)*pr,pth/(r^2),-(pr^2/r^2 - pth^2/r^3 + E2/(r^2*(1-2/r)^2) + (L/(r*sin(th))-B*r*sin(th))*(-L/(r^2*sin(th))-B*sin(th))),-((L/(r*sin(th))-B*r*sin(th))*(-L*cos(th)/(r*sin(th)^2)-B*r*cos(th)));");
  vf.setParameter("L", interval(10)); vf.setParameter("B", interval(1)); vf.setParameter("E2", interval(31)/interval(50));
  IOdeSolver solver(vf, order); if(argc>4 && atof(argv[4])>0){ solver.setStep(interval(atof(argv[4]))); solver.turnOffStepControl(); } ITimeMap tm(solver);
  IVector x(4); x[0]=2.9971835650757948; x[1]=interval::pi().mid(); x[1]=x[1]/2; x[2]=0.45940041035594265; x[3]=atof(argv[3]);
  IVector rr(4); rr[0]=interval(-s,s);
  C0HOTripletonSet set(x, rr);
  for (int k=1;k<=8;k++){ interval t = interval(k)*5; tm(t,set); IVector y=IVector(set); cout<<"t="<<k*5<<" diam:"; for(int i=0;i<4;i++) cout<<" "<<diam(y[i]).rightBound()/s; cout<<"  steps "<<endl; }
}
