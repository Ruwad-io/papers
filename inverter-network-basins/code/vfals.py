"""Falsification of the voltage theorem: integrate theta,u,E (3N states) from extreme states of the certified set."""
import sys,numpy as np
from scipy.integrate import solve_ivp
from volt import *
rng=np.random.default_rng(5)
for nm in sys.argv[1:]:
    W,S,E=model(nm);N=len(S);nq=.01;tau=.008;R=best(W,S,E,tau,.01,nq)*.995;mg,rho,e1=check(W,S,E,R,tau,.01,nq)
    A0=W.real;B0=-W.imag;m=.01*P.W0/S;nu=nq/S/abs(E);P0=A0.sum(1);Q0=W.imag.sum(1);wmax=[0,0];end=0
    for q in range(12):
        tE=rng.choice([.002,.02,.2,2.],N) if q%2 else np.full(N,.02)
        def rhs(t,y):
            p,u,e=y[:N],y[N:2*N],y[2*N:];r=(1+e);C,Sn=np.cos(p)*r,np.sin(p)*r
            Pp=C*(A0@C)+Sn*(A0@Sn)+Sn*(B0@C)-C*(B0@Sn)          # sum r_i r_j [A cos d + B sin d]
            Qq=-(C*(B0@C)+Sn*(B0@Sn)-(Sn*(A0@C)-C*(A0@Sn)))       # sum r_i r_j [-B cos d + A sin d]
            return np.r_[u,(-m*(Pp-P0)-u)/tau,(-e-nu*(Qq-Q0))/tE]
        if q==0: assert abs(rhs(0,np.zeros(3*N))).max()<1e-9
        z=rng.integers(0,2,N)*R*1.;p=np.where(rng.random(N)<.5,z,rng.integers(0,2,N)*R*1.);e=rng.choice([-1,1],N)*rho*R
        s=solve_ivp(rhs,(0,20),np.r_[p,(z-p)/(2*tau),e],method='LSODA',rtol=1e-8,atol=1e-10)
        p=s.y[:N];z=p+2*tau*s.y[N:2*N];e=s.y[2*N:];sp_=lambda a,b:a.max(0)-b.min(0)
        V=np.max([sp_(z,z),sp_(p,z)/(1+e1),sp_(z,p)/(1+e1),sp_(p,p)/(1+e1*(1+1e-6)),abs(e).max(0)/rho],0)
        wmax[0]=max(wmax[0],V.max()/R);wmax[1]=max(wmax[1],np.diff(V).max());end=max(end,V[-1]/R)
    print(nm,'R',round(np.degrees(R),1),'rho*R',round(rho*R,4),'eps1',round(e1,4),'max V/R',wmax[0],'max increase',wmax[1],'end',end,flush=True)
