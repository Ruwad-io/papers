"""Proposer: writes res/<case>.json, the exact (binary64) data of the structure-preserving model."""
import sys,json,numpy as np
from sp import spmodel
import params as p
for nm in sys.argv[1:]:
    m=spmodel(nm,p.X,p.LOAD,frozen=True); al=np.where(m['alive'])[0]; pos={int(b):i for i,b in enumerate(al)}
    C=[(pos[int(i)],pos[int(j)]) for i,j in zip(m['row'],m['col'])]; W=m['W'];V=m['V']
    Yv=np.conj(W/V[m['row']])/V[m['col']]
    T=np.tan(m['alpha']) if m['alpha']<np.pi/2 else None
    g=m['g'];assert g['ok'],nm; import collections
    gs=collections.defaultdict(float);phys=collections.Counter()
    for l,(f,t) in enumerate(zip(g['f'],g['t'])):
        gs[f,t]+=(g['y'][l]/abs(g['tap'][l])**2).real;gs[t,f]+=g['y'][l].real;phys[f,t]+=1;phys[t,f]+=1
    Y0=g['Y'];real=lambda i,j:(i,j) in phys and abs(Y0[i,j]-yv[i,j])<1e-9*abs(Y0[i,j])
    yv={(int(i),int(j)):y for i,j,y in zip(m['row'],m['col'],Yv)}
    # self conductance removed at i when corridor i-j opens; None for equivalent branches created by the elimination
    selfg=[float(gs[i,j]).hex() if real(int(i),int(j)) and real(int(j),int(i)) else None for i,j in zip(m['row'],m['col'])]
    d=dict(selfg=selfg,load=[float(abs(z.real)).hex() for z in g['Sd'][al]],nzero=int((abs(g['Sd'][al])<1e-9)[~g['hasg'][al]].sum()),norating=int(g['hasg'].sum()-len(m['gb'])),case=nm,n=len(al),bus=[int(x) for x in m['g']['num'][al]],V=[[v.real.hex(),v.imag.hex()] for v in V[al]],
      edges=[[i,j,y.real.hex(),y.imag.hex()] for (i,j),y in zip(C,Yv)],
      gfm=[[pos[int(b)],e.real.hex(),e.imag.hex(),float(x).hex(),float(p.DROOP*p.W0/S).hex()] for b,e,x,S in zip(m['gb'],m['E'],m['x'],m['S'])],
      tau=p.TAU.hex(),sigma=[p.SIGMA_NUM,p.SIGMA_DEN],T=None if T is None else float(np.nextafter(T*(1+1e-9),9e9)).hex(),eliminated=int(m['nel']))
    json.dump(d,open(f'res/{nm}.json','w'))
