from common import *
from multiprocessing import Pool
from scipy.optimize import fsolve
# solve (u,t) for two prescribed upper heights, then locate the lower cycle
def job(a):
    p1,p2,v,w=a;T,F=K(p1,p2);B=1+v;L=np.sqrt(B/(2-B));z=v*w
    par=lambda c:(-1,B,z*F*c[0],(z*T*c[1]-w)/(2*L),w)
    c=fsolve(lambda c:[D(p,*par(c))/z*100 for p in (p1,p2)],[1,1],xtol=1e-9)
    g=np.geomspace(.02,1.9,26)
    up=roots(lambda p:D(p,*par(c)),g);lo=roots(lambda q:low(q,*par(c)),np.geomspace(3e-4,1.9,30))
    return f"{a} u/(vwF),t/(vwT)={c.round(4)} up={np.round(up,6)} low={lo} pred q=-vK={2*v*F:.6f}"
if __name__=='__main__':
    with Pool(4) as P:
        for r in P.imap(job,[(.5,1.,-.1,.1),(.5,1.,-.05,.05),(.5,1.,-.02,.02),(.2,.6,-.05,.05),(.2,.6,-.02,.02),(.5,1.,.05,.05)]):print(r,flush=True)
