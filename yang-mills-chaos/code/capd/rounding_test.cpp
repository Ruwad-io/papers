#include <iostream>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
int main(){ cout.precision(20);
 interval a = interval(1.)/interval(3.); cout<<a.leftBound()<<" "<<a.rightBound()<<" "<<(a.leftBound()<a.rightBound())<<endl;
 interval b = interval(0.1)+interval(0.2); cout<<b.leftBound()<<" "<<b.rightBound()<<" "<<(b.leftBound()<b.rightBound())<<endl;
 interval c = sqrt(interval(2.)); cout<<(c.leftBound()<c.rightBound())<<endl;
 interval d = exp(interval(1.)); cout<<(d.leftBound()<d.rightBound())<<endl;
 interval e = interval(-1.)/interval(3.); cout<<(e.leftBound()<e.rightBound())<<endl;
}
