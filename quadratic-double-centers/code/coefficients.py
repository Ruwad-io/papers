from common import *
# ratios to the closed forms of Lemma 1 (should be 1), and centre components for A != -1 (should be 0)
for p in (1.0,.5,.2,.1):
    H=1/p+p/4;k=1-4/p**2;e=1e-4
    du=(D(p,-1,1,e,0,0)-D(p,-1,1,-e,0,0))/(2*e)
    dt=(D(p,-1,1,0,e/2,0)-D(p,-1,1,0,-e/2,0))/(2*e)
    h=.01
    def F(v,w,A=-1.):
        B=v-A; L=np.sqrt(B*(A+2)/(A*(B-2))); return D(p,A,B,0,-w/(2*L),w)
    m=(F(h,h)-F(-h,h)-F(h,-h)+F(-h,-h))/(4*h*h)
    a=max(abs(F(0,.05,A)) for A in (-1.05,-.95)); b=abs(F(.05,0,-.95))
    print(p,du/(4*np.pi*(1-H*H)/k),dt/(np.pi*(H-1)/k),m/(2*np.pi*np.log((H+1)/2)/k),'centres offslice',a,b)
