import os
import sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pk import *
def allcross(c,s,u,K,h=1e-4):
    X=phi(c,s,u); t=0; out=[]; first=True
    while len(out)<K:
        Y=rk4(X,h); d0,d1=d(X),d(Y)
        for m in range(3):
            if d0[m]==0 and first: continue
            if d0[m]*d1[m]<0:
                a,b=0.,h
                for _ in range(60):
                    mid=(a+b)/2; Z=rk4(X,mid)
                    if d(Z)[m]*d0[m]>0: a=mid
                    else: b=mid
                out.append(psi(m,rk4(X,(a+b)/2)))
        first=False; X=Y; t+=h
    return out
for cert,c in [('certif_c1',1.0),('certif_delta1',3**-1.5)]:
    Hs=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificats', '')+cert+'/resume.json'))['hsets']
    for src,K in [('N0',2),('N1',12),('M',12),('N2',2)]:
        z=np.array(Hs[src]['z'])
        its=allcross(c,z[0],z[1],K)
        for j,p in enumerate(its[:-1],1):
            dmin=min((max(abs(norm(Hs[n],p))),n) for n in Hs)
            print(cert,src,"P^%d"%j,"min_n max|coord norm. dans n| =",round(dmin[0],2),dmin[1])
