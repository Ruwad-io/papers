# Figure 1 of the paper (illustration only)
import os, sys
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stable_arc as sa
g = np.array(sa.node[:-1]) + sa.H/2; mid = (np.array(sa.lo) + np.array(sa.hi))/2
S_=lambda y:np.interp(y,g,mid);P_=lambda x:1.4*x*x-1+S_(.3*x)
X,Y=np.meshgrid(np.linspace(-1.36,1.36,1400),np.linspace(-.55,.46,900))
q=[(-1.33,.42),(1.32,.133),(1.245,-.14),(-1.06,-.5)]
ins=np.ones_like(X,bool)
for i in range(4):
    (u,v),(r,s)=q[i],q[(i+1)%4];ins&=((r-u)*(Y-v)-(s-v)*(X-u))<=0
X1=1-1.4*X**2+Y;Y1=.3*X
K=ins&(Y>P_(X))&(1.4*X1**2-1+S_(.3*X1)>Y1)&(X1>0); X2=1-1.4*X1**2+Y1;K&=(X2<0)&(.3*X1<P_(X2))
x=.1;y=.1;O=[]
for i in range(60000):
    x,y=1-1.4*x*x+y,.3*x
    if i>50:O.append((x,y))
O=np.array(O)
plt.rcParams.update({'font.family':'serif','mathtext.fontset':'cm','font.size':11})
f,ax=plt.subplots(1,2,figsize=(9,3.4),gridspec_kw={'width_ratios':[2.1,1]});p=ax[0]
p.contourf(X,Y,K.astype(float),[.5,1.5],colors=['#cccccc']);p.plot(O[:,0],O[:,1],'.',ms=.7,mew=0,color='#444444',rasterized=True)
p.plot(*zip(*(q+q[:1])),color='k',lw=1)
C=np.where(ins,Y-P_(X),np.nan);p.contour(X,Y,C,[0],colors='k',linewidths=1.8)
for t,u in(('$A$',(-1.0,-.1)),('$B$',(-.45,.08)),('$C$',(1.05,-.05)),('$K$',(0,.2))):p.text(*u,t,fontsize=14,ha='center',bbox=dict(fc='white',ec='none',pad=1,alpha=.8))
p.axis('off');r=ax[1]
for a_ in(90,210,330):r.plot([0,np.cos(np.radians(a_))],[0,np.sin(np.radians(a_))],color='k',lw=1.6)
for a_,t,dx,dy,ha in((90,r'$\pi(\gamma_3)$',.18,0,'left'),(210,r'$\pi(\gamma_1)$',-.05,.28,'right'),(330,r'$\pi(\gamma_2)$',.05,.28,'left')):
    u=.75*np.cos(np.radians(a_)),.75*np.sin(np.radians(a_));r.plot(*u,'o',color='k',ms=6);r.text(u[0]+dx,u[1]+dy,t,ha=ha,va='center',fontsize=15)
r.set_aspect('equal');r.set_xlim(-1.6,1.6);r.set_ylim(-.8,1.2);r.axis('off');f.tight_layout();f.savefig(sys.argv[1],dpi=300)
