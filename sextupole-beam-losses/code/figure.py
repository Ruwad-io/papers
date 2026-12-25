# Figure 1 of the paper. usage: python3 figure.py data/theorem3 paper/fig1.pdf   (reads inv.txt or inv.txt.gz, result_*.txt, simulation.txt)
import sys,os,re,gzip,math
import numpy as np,matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
D,out=sys.argv[1:3];a=.045;c1=.962
plt.rcParams.update({'font.family':'serif','mathtext.fontset':'cm','font.size':9,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
S,L='k','.5'
p=os.path.join(D,'inv.txt');f=open(p) if os.path.exists(p) else gzip.open(p+'.gz','rt')
T=[]
for l in f:
    n,i,j,k,m,r,s=l.split()
    if n=='I1' and k==m=='0': T.append((int(i),int(j),complex(float(r),float(s))))
def I1(x,p):
    z=complex(x,-p);return sum((1 if i==j else 2)*(k*z**i*z.conjugate()**j).real for i,j,k in T)
C=[]
for t in np.linspace(0,2*math.pi,361):
    lo,hi=0.,.06
    for _ in range(30):
        m=(lo+hi)/2
        if I1(m*math.cos(t),m*math.sin(t))<c1*a*a: lo=m
        else: hi=m
    C.append((lo*math.cos(t)/a,lo*math.sin(t)/a))
C=np.array(C);print('min and max of x/a on the curve: %.4f %.4f'%(C[:,0].min(),C[:,0].max()))
n,P,Q=[],[],[]
for k in('3e8','3.4e8','4e8','5e8'):
    m=re.search(r'LOSS >= (\S+) \| linear: LOSS <= (\S+)',open(os.path.join(D,'result_%s.txt'%k)).read());n.append(float(k)/1e8);P.append(float(m[1]));Q.append(float(m[2]))
M=np.array([[float(x) for x in re.search(r'n=(\S+) .*sextupole (\S+) \+- (\S+)  linear (\S+) \+- (\S+)',l).groups()] for l in open(os.path.join(D,'simulation.txt'))])
sn=M[:,0]/25e-14/1e8;q=(M[:,1]>1e-5)&(sn<5.01);sn,M=sn[q],M[q]
F,(A,B,G)=plt.subplots(1,3,figsize=(6.9,2.45),gridspec_kw=dict(width_ratios=[1.05,1.15,1.1]))
t=np.linspace(0,2*math.pi,400);r=math.sqrt(c1)
A.plot(r*np.cos(t),r*np.sin(t),'--',color=L,lw=1);A.plot(*C.T,color=S,lw=1.3)
for s in(-1,1): A.axvline(s,color='k',lw=.6)
A.set_aspect('equal');A.set_xlim(-1.12,1.12);A.set_ylim(-1.12,1.12);A.set_xticks([-1,0,1],['$-a$','0','$a$']);A.set_yticks([-1,0,1],['$-a$','0','$a$']);A.set_xlabel('$x$');A.set_ylabel('$p$',labelpad=-6)
I=A.inset_axes([.3,.3,.4,.4]);I.plot(r*np.cos(t),r*np.sin(t),'--',color=L,lw=1);I.plot(*C.T,color=S,lw=1.3);I.axvline(-1,color='k',lw=.6);k=C[C[:,0].argmin()];I.set_xlim(-1.02,-.94);I.set_ylim(k[1]-.16,k[1]+.16);I.set_xticks([]);I.set_yticks([])
for s in I.spines.values(): s.set_visible(True);s.set_lw(.5)
for j,c,lab in((1,S,'with sextupole'),(3,L,'without')):
    B.plot(sn,M[:,j],color=c,lw=1,ls='-' if j==1 else '--');B.fill_between(sn,M[:,j]-M[:,j+1],M[:,j]+M[:,j+1],color=c,alpha=.2,lw=0)
B.plot(n,P,'^',color=S,ms=4.5,label='with: proved $\\geq$');B.plot(n,Q,'v',mfc='w',mec='k',ms=4.5,mew=.8,label='without: proved $\\leq$')
B.set_yscale('log');B.set_xlabel(r'turns $n$ ($10^8$)');B.set_ylabel('loss probability');B.legend(frameon=False,fontsize=7.5,loc='lower right',handletextpad=.1,borderaxespad=0)
R=M[:,1]/M[:,3];e=R*np.hypot(M[:,2]/M[:,1],M[:,4]/M[:,3])
G.plot(sn,R,color='.35',lw=1,ls='-');G.fill_between(sn,R-e,R+e,color='.35',alpha=.2,lw=0);G.plot(n,[x/y for x,y in zip(P,Q)],'^',color=S,ms=4.5);G.axhline(1,color='k',lw=.6,ls=':')
G.text(3.05,1.03,'no effect',fontsize=7.5);G.text(4.25,1.62,'simulation',fontsize=7.5,color='.35');G.text(4.1,1.2,'proved $\\geq$',fontsize=7.5,color=S);G.set_ylim(.95,1.9);G.set_xlabel(r'turns $n$ ($10^8$)');G.set_ylabel('ratio with / without')
F.tight_layout(w_pad=.8);F.savefig(out)
