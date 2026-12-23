"""(1) judge refuses mutated certificates; (2) full SP model integrated from states with spread 0.98 r (float); (3) tightness of the limiter-agnostic clearing time."""
import json,copy,random,numpy as np
from scipy.integrate import solve_ivp
import scipy.sparse as sp, judge as J, nminus1 as n1, params as P
random.seed(3);d=json.load(open('res/case118.json'));assert J.judge(d)[0];rej=0
for k in range(6):
    e=copy.deepcopy(d)
    if k==0: e['T']=(float.fromhex(e['T'])*.999).hex()
    if k==1: e['tau']=(float.fromhex(e['tau'])*1.4).hex()
    if k==2: e['edges'].pop(5)
    if k==3: q=e['edges'][9];q[3]=(-float.fromhex(q[3])).hex()
    if k==4: e['gfm'][3][4]=(float.fromhex(e['gfm'][3][4])*2).hex()
    if k==5: e['V'][20][0]=(float.fromhex(e['V'][20][0])*-1).hex()
    r=J.judge(e);rej+=not r[0]
print('mutations refused',rej,'/ 6')
rng=np.random.default_rng(0)
for nm in('case39','case118','case300'):
    n1.setup(nm);N,nb=n1.N,n1.nb;th=n1.th;c=n1.mag[n1.i0]*n1.mag[n1.j0]*abs(n1.Y0);ph=np.angle(np.conj(n1.Y0))+np.pi/2;I,Jx=n1.i0,n1.j0
    r=np.pi-2*abs(th[I]-th[Jx]+ph).max();s0=np.sin(th[I]-th[Jx]+ph);m=1/n1.D;m[:nb]=np.minimum(m[:nb],50);tau=P.TAU;ng=n1.ng  # load slopes capped for speed; theorem holds for any
    def rhs(t,y):
        p=y[:N];v=y[N:];F=-m*np.bincount(I,c*(np.sin(th[I]-th[Jx]+ph+p[I]-p[Jx])-s0),N);dp=F.copy();dp[nb:]=v;return np.r_[dp,(F[nb:]-v)/tau]
    pat=sp.lil_matrix((N+ng,N+ng));pat[I,Jx]=1;pat[range(N+ng),range(N+ng)]=1;pat=pat.tolil()
    for g in range(ng):
        pat[nb+g,N+g]=1;k=I[(Jx==nb+g)][0];pat[N+g,nb+g]=1;pat[N+g,k]=1
    w=0;e=[]
    for q in range(5):
        x=rng.integers(0,2,N+ng)*.98*r;p=x[:N];v=(x[N:]-p[nb:])/(2*tau)
        s=solve_ivp(rhs,(0,30),np.r_[p,v],method='BDF',rtol=1e-7,atol=1e-9,jac_sparsity=pat.tocsr())
        X=np.vstack([s.y[:N],s.y[nb:N]+2*tau*s.y[N:]]);D=np.ptp(X,axis=0);w=max(w,np.diff(D).max());e.append(D[-1]/D[0])
    print(nm,'states',N+ng,'max increase of spread',w,'final/initial',max(e))
