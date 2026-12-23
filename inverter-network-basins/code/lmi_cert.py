"""Producer of certificates for condition (eq:lead): semidefinite relaxations + branch and bound (floating point, untrusted).
usage: python3 lmi_cert.py IMAX D(deg) maxnodes case[:line] ...   -> certs/<case>_<line>_<IMAX>_<D>.json.gz ; checked by lmi_check.py
node = ('leaf',lam) | ('b',k,angle,node_lo,node_hi) | ('m',k,node_lin,node_sat) ; lam: N x 16 multipliers."""
import sys,time,os,json,gzip,numpy as np,free as F,ipm
from ipm import Net,solve,her,Lw
from multiprocessing import Pool
CH=1;LO=.25;ETA=.01;TOL=-1e-9
def full(L,N):
    idx,y=L;v=np.zeros(N*ipm.K);v[idx]=y;return v.reshape(N,ipm.K)[:,:16].copy()
def jrho(k):
    N=n.N;f=np.zeros((N,7,7));sc=(1+n.rho[k])**2;f[k]=-her(Lw,Lw)/sc
    r,t,L,M=solve(n,0,1,D,[(-D,0)]*N,['lin' if v<0 else None for v in n.rho],0,1e9,fo=f)
    if r not in('stall','low') or not t<0: return None
    t=t-1e-7;v=np.sqrt(-t*sc)-1
    return (float(t),full(L,N),float(v)) if v<n.rho[k] else None
def bb(a):
    i,sg=a;N=n.N;cnt=0;t0=time.time();sn=n.sens[i].copy();sn[i]=0;sn/=sn.max();sn[i]=1
    root=[None];st=[([(0,0) if k==i else ((-D,0) if sg>0 else (0,D)) for k in range(N)],['lin' if v<0 else None for v in n.rho],root,0)]
    while st:
        box,mode,par,pos=st.pop();cnt+=1
        if cnt>MX: return a,None,cnt,time.time()-t0
        r,t,L,M=solve(n,i,sg,D,box,mode,ETA,TOL)
        if r=='ok': par[pos]=('leaf',full(L,N));continue
        if M is None or time.time()-t0>TMAX: return a,None,cnt,time.time()-t0
        ga=[]
        for k in range(N):
            m=M[k,:,k,:];m=m/m[0,0];e=m[0,5]+1j*m[0,6]
            if box[k][1]-box[k][0]>1e-6: ga.append((sn[k]*(1-abs(e)**2),'b',k,np.angle(e)))
            if mode[k] is None: ga.append((.05*sn[k]*(m[1,1]+m[2,2]-m[0,1]**2-m[0,2]**2),'m',k,0))
        if not ga: return a,None,cnt,time.time()-t0
        # chain: split on the first few variables at once, following the child that contains the steady state
        ga.sort(reverse=True);seen=set()
        for g,ty,k,an in ga:
            if len(seen)>=CH or (seen and g<.15*ga[0][0]): break
            if k in seen: continue
            seen.add(k)
            if ty=='m':
                nd=['m',k,None,None];par[pos]=nd;mm=list(mode);mm[k]='sat';st.append((box,mm,nd,3));mode=list(mode);mode[k]='lin';par,pos=nd,2
            else:
                lo,hi=box[k];w=hi-lo;an=float(min(max(an,lo+LO*w),hi-LO*w));nd=['b',k,an,None,None];par[pos]=nd
                near=3 if abs(lo)<abs(hi) else 4;bs={3:(lo,an),4:(an,hi)};bx=list(box);bx[k]=bs[7-near];st.append((bx,mode,nd,7-near));box=list(box);box[k]=bs[near];par,pos=nd,near
        st.append((box,mode,par,pos))
    return a,root[0],cnt,time.time()-t0
def plain(o):
    if isinstance(o,np.ndarray): return [plain(v) for v in o.tolist()] if o.dtype!=complex else dict(re=o.real.tolist(),im=o.imag.tolist())
    if isinstance(o,(np.floating,np.integer)): return o.item()
    if isinstance(o,(list,tuple)): return [plain(v) for v in o]
    return o
def save(C,f):
    d={k:plain(C[k]) for k in ('case','line','IM','D','eta','Z','x','E','S','Im','m','Om','th','P0','rounds')}
    d['trees']=[[i,sg,plain(t)] for (i,sg),t in sorted(C['trees'].items())]
    with gzip.open(f,'wt') as h: json.dump(d,h)
def run(nm,l,IM,Ddeg,procs=4):
    global n,D
    t0=time.time();q=F.post(nm,l)
    if q is None or isinstance(q,str): return dict(case=nm,line=l,status='island' if q is None else q)
    n=Net(q,IM);D=float(np.radians(Ddeg));n.rho=(abs(n.E)+abs(n.Z)@n.Im)/(n.x*n.Im)-1+1e-9;rounds=[]
    for it in range(12):
        with Pool(procs) as p: R=p.map(jrho,range(n.N),chunksize=1)
        new=np.array([r[2] if r else v for r,v in zip(R,n.rho)]);dl=(n.rho-new).max();rounds.append([(r[0],r[1]) if r else None for r in R]);n.rho=new
        if dl<.03: break
    t1=time.time();jobs=[(i,s) for i in range(n.N) for s in(1,-1)];T={}
    with Pool(procs) as p:
        for a,tr,c,dt in p.imap_unordered(bb,jobs,chunksize=1):
            T[a]=(tr,c)
            if n.N>20: print(' ',a,c,round(dt),flush=True)
            if tr is None and STOP: p.terminate();break
    bad=[a for a in T if T[a][0] is None]
    C=dict(case=nm,line=l,IM=IM,Ddeg=Ddeg,D=D,eta=ETA,Z=q['Z'],x=q['x'],E=q['E'],S=q['S'],Im=n.Im,m=q['m'],Om=float(q['Om']),th=q['th'],P0=q['P0'],rounds=rounds,trees={a:T[a][0] for a in T},
        status='ok' if not bad and len(T)==len(jobs) else 'fail',nodes=sum(v[1] for v in T.values()),maxnodes=max(v[1] for v in T.values()),bad=bad,time=(round(t1-t0,1),round(time.time()-t1,1)))
    os.makedirs('certs',exist_ok=True)
    if C['status']=='ok': save(C,f'certs/{nm}_{l}_{IM}_{Ddeg:g}.json.gz')
    return C
STOP=True;TMAX=float(os.environ.get('TMAX',1e9));CH=int(os.environ.get('CH',1));LO=float(os.environ.get('LO',.25))
if __name__=='__main__':
    IM=float(sys.argv[1]);Dd=float(sys.argv[2]);MX=int(sys.argv[3])
    for s in sys.argv[4:]:
        nm,_,l=s.partition(':')
        for l in ([int(l)] if l not in('','all') else ([-1] if l=='' else range(-1,len(F.mk(nm)[0]['f'])))):
            C=run(nm,l,IM,Dd);print(nm,l,IM,Dd,C['status'],*(() if 'nodes' not in C else ('N',len(C['x']),'nodes',C['nodes'],'max',C['maxnodes'],'bad',C['bad'][:4],'time',C['time'],'rounds',len(C['rounds']))),flush=True)
