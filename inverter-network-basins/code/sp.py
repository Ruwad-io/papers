"""Structure-preserving model: eliminate zero-injection buses touching a negative-reactance branch, add GFM nodes."""
import sys,numpy as np,scipy.sparse as sp,time
from grid import prep
from kron import build
def spmodel(nm,X=.15,load=.8,frozen=False):
    g=prep(nm);n=g['n'];V=g['V'];Y=g['Y'].tolil(); gb,S,x,E,Sg=build(g,X,load)
    inj=abs(g['Sd'])+abs(g['Sg'])*g['hasg']; zero=(inj<1e-9)&~g['hasg']
    alive=np.ones(n,bool)
    def badrows():
        C=Y.tocoo(); m=(C.row!=C.col)&(abs(C.data)>1e-12); r,c,v=C.row[m],C.col[m],C.data[m]
        W=V[r]*np.conj(v*V[c]); a=np.arctan2(W.real,-W.imag); return r,c,W,a
    nel=0
    xneg=np.zeros(n,bool); q=g['y'].imag>=0; xneg[g['f'][q]]=1; xneg[g['t'][q]]=1
    for _ in range(30):
        r,c,W,a=badrows(); b=abs(a)>=np.deg2rad(80)
        cand=np.unique(np.r_[r[b],c[b]]); cand=[k for k in cand if zero[k] and alive[k] and (xneg[k] or not frozen)]
        if not cand: break
        used=set()
        for k in cand:
            nb=[j for j in Y.rows[k] if j!=k and Y[k,j]!=0]
            if used&(set(nb)|{k}): continue
            used|=set(nb)|{k}; ykk=Y[k,k]
            col={i:Y[i,k] for i in nb}; row={j:Y[k,j] for j in nb}
            for i in nb:
                for j in nb: Y[i,j]=Y[i,j]-col[i]*row[j]/ykk
            for i in nb: Y[i,k]=0;Y[k,i]=0
            alive[k]=False;nel+=1
    r,c,W,a=badrows(); 
    acp=np.angle(E)-np.angle(V[gb])
    al=max(abs(a).max(),abs(acp).max())
    return dict(g=g,V=V,row=r,col=c,W=W,a=a,E=E,gb=gb,S=S,x=x,Sg=Sg,alive=alive,nel=nel,alpha=al,acp=acp)
if __name__=='__main__':
    for nm in sys.argv[1:]:
        t=time.time();m=spmodel(nm);aa=np.degrees(abs(m['a']))
        print(f"{nm:18s} buses={m['alive'].sum()} (elim {m['nel']}) gfm={len(m['gb'])} edges={len(aa)//2} alpha={np.degrees(m['alpha']):.1f} r={180-2*np.degrees(m['alpha']):.1f} n>90:{(aa>=90).sum()} coupling max={np.degrees(abs(m['acp'])).max():.1f} {time.time()-t:.0f}s",flush=True)
