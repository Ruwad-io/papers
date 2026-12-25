"""certified clearing time from D (Corollary freeclear), |P|<=Imax|E| during the fault. rounded down to 1 ms, margin 1e-6 rad"""
import numpy as np
TAU=.008
def tc(C,D=None):
    D=C['D'] if D is None else D;Im=C['Im'];m=C['m'];cap=Im*abs(C['E']);hi=m*(C['P0']+cap);lo=m*(C['P0']-cap);b=-C['th'];Om=C['Om'];t=0.
    for T in np.arange(1,600)*1e-3:
        e=1-np.exp(-T/TAU);A1=T-TAU*e;A2=T+TAU*e;sh=2*TAU*Om
        if max((b+hi*A1).max(),(b+hi*A2-sh).max())-min((b+lo*A1).min(),(b+lo*A2-sh).min())+1e-6<D: t=T
        else: break
    return round(float(t),3)
if __name__=='__main__':
    import free as F
    for nm in 'case4gs case5 case6ww case9 case14 case30 case57 case39 case24_ieee_rts case118'.split():
        q=F.post(nm,-1);q['Im']=1.2*q['S'];print(nm,[tc(q,np.radians(d)) for d in (10,20,30,45,60,80,90)])
