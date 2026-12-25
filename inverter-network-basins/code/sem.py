"""Semantic test of lmi_check: at true solutions of the limited network inside a box, y'Sy + t must be <= functional (all constraints hold)."""
import sys,numpy as np
from lmi_check import Chk,load
import free as F
C=load(sys.argv[1]);c=Chk(C);c.debug=[];print(c.run()['ok']);N=c.N;r=np.random.default_rng(0);bad=0;tot=0;mn=9;gap=[]
for i,box,mode,obj,t,S,lam in c.debug[::max(1,len(c.debug)//400)]:
    lo=np.array([b[0] for b in box]);hi=np.array([b[1] for b in box]);psi=lo+(hi-lo)*np.where(r.random((200,N))<.3,r.integers(0,2,(200,N)),r.random((200,N)))
    e=np.exp(1j*psi);E=c.E*e;I,dev,res=F.solve(c.Z,c.x,E,c.Im);w=(E-I@c.Z.T)/(1j*c.x)/c.Im;I=I/c.Im
    ok=np.ones(200,bool)
    for k in range(N): ok&=(abs(w[:,k])<=1) if mode[k]=='lin' else (abs(w[:,k])>=1) if mode[k]=='sat' else True
    ek=[k for k in range(N) if k!=i and mode[k]!='lin'];Y=[np.ones(200)]
    for k in range(N): d=I[:,k]-c.a[k];Y+=[d.real,d.imag]
    for k in ek: Y+=[(e[:,k]-1).real,(e[:,k]-1).imag]
    Y=np.array(Y);q=np.einsum('ip,ij,jp->p',Y,S.astype(float),Y)
    if isinstance(obj,tuple): f=-abs(w[:,obj[1]])**2
    else:
        u=c.E[i]/abs(c.E[i]);f=obj*((np.conj(u)*I[:,i]).real-(np.conj(u)*c.a[i]).real)
        x=-obj*psi;l=np.sin(x-c.D/2)+np.sin(c.D/2);l[:,i]=0;f=f-c.eta*l.sum(1)*c.wt[i]
    g=(f-t-q)[ok];tot+=ok.sum();bad+=(g<-1e-8).sum();gap+=[g.min()] if ok.any() else []
print('points',tot,'violations',bad,'min slack',min(gap))
