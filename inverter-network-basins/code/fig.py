import numpy as np,json,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from volt import *
plt.rcParams.update({'font.family':'serif','font.size':9,'mathtext.fontset':'cm'})
f,(a,b)=plt.subplots(1,2,figsize=(6.3,2.4));rng=np.random.default_rng(2)
W,S,E=model('case39');N=len(S);nq=.01;tau=.008;R=best(W,S,E,tau,.01,nq)*.995;_,rho,e1=check(W,S,E,R,tau,.01,nq)
A0=W.real;B0=-W.imag;m=.01*P.W0/S;nu=nq/S/abs(E);P0=A0.sum(1);Q0=W.imag.sum(1);tE=.02;te=np.linspace(0,1.2,600)
def rhs(t,y):
    p,u,e=y[:N],y[N:2*N],y[2*N:];r=1+e;C,s=np.cos(p)*r,np.sin(p)*r
    return np.r_[u,(-m*(C*(A0@C)+s*(A0@s)+s*(B0@C)-C*(B0@s)-P0)-u)/tau,(-e-nu*(-(C*(B0@C)+s*(B0@s)-s*(A0@C)+C*(A0@s))-Q0))/tE]
for k in range(12):
    z=rng.integers(0,2,N)*R;p=np.where(rng.random(N)<.5,z,rng.integers(0,2,N)*R);e=rng.choice([-1,1],N)*rho*R
    s=solve_ivp(rhs,(0,1.2),np.r_[p,(z-p)/(2*tau),e],method='LSODA',rtol=1e-8,atol=1e-10,t_eval=te);p=s.y[:N];z=p+2*tau*s.y[N:2*N];e=s.y[2*N:];d=lambda x,y:x.max(0)-y.min(0)
    a.plot(te,np.degrees(np.max([d(z,z),d(p,z)/(1+e1),d(z,p)/(1+e1),d(p,p)/(1+e1+1e-10),abs(e).max(0)/rho],0)),color='k',lw=.6,alpha=.6)
a.set_xlabel('time (s)');a.set_ylabel(r'$\mathcal{V}$ (degrees)');a.set_title('(a)',fontsize=9);a.set_ylim(0)
for c,l,ls in(('case39','IEEE 39','-'),('case_RTS_GMLC','RTS-GMLC','--'),('case118','IEEE 118',':')):
    t=np.sort([q[4] for q in json.load(open(f'res/fault_{c}.json')) if q[2]=='ok']);b.step(np.r_[t,.3],np.r_[1-np.arange(len(t))/len(t),0],color='k',ls=ls,lw=1,label=l)
b.set_xlabel('certified clearing time (s)');b.set_ylabel('fraction of cases');b.set_title('(b)',fontsize=9);b.legend(frameon=False,fontsize=8,loc='lower left');b.set_xlim(0,.3)
for x in(a,b):x.spines[['top','right']].set_visible(False)
f.tight_layout();f.savefig('paper/fig1.pdf')
