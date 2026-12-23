"""Read a MATPOWER case, solve the power flow (float), return edge data."""
import re, sys, glob, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def load(name):
    f=glob.glob(f'/tmp/mp/x/**/{name}.m',recursive=True)[0]
    t=re.sub(r'%[^\n]*','',open(f).read()); d={}
    d['baseMVA']=float(re.search(r'mpc\.baseMVA\s*=\s*([\d.eE+]+)',t).group(1))
    for k in('bus','gen','branch'):
        m=re.search(r'mpc\.%s\s*=\s*\[(.*?)\]\s*;'%k,t,re.S).group(1)
        rows=[[float(x) for x in re.split(r'[\s,]+',r.strip())] for r in re.split(r'[;\n]',m) if r.strip()]
        n=min(map(len,rows)); d[k]=np.array([r[:n] for r in rows])
    return d
def prep(name):
    c=load(name); b=c['bus']; b=b[b[:,1]!=4]; S=c['baseMVA']
    idx={int(x):i for i,x in enumerate(b[:,0])}; n=len(b)
    br=c['branch']; br=br[br[:,10]>0]; br=np.array([r for r in br if int(r[0]) in idx and int(r[1]) in idx])
    g=c['gen']; g=np.array([r for r in g[g[:,7]>0] if int(r[0]) in idx])
    f=np.array([idx[int(x)] for x in br[:,0]]); t=np.array([idx[int(x)] for x in br[:,1]])
    y=1/(br[:,2]+1j*br[:,3]); tap=np.where(br[:,8]==0,1,br[:,8])*np.exp(1j*np.deg2rad(br[:,9])); bc=1j*br[:,4]/2
    Yff=(y+bc)/abs(tap)**2; Yft=-y/np.conj(tap); Ytf=-y/tap; Ytt=y+bc
    ysh=(b[:,4]+1j*b[:,5])/S
    Y=sp.csr_matrix((np.r_[Yff,Yft,Ytf,Ytt,ysh],(np.r_[f,f,t,t,range(n)],np.r_[f,t,f,t,range(n)])),(n,n))
    gb=np.array([idx[int(x)] for x in g[:,0]])
    Pg=np.zeros(n);np.add.at(Pg,gb,g[:,1]/S); Pm=np.zeros(n);np.add.at(Pm,gb,g[:,8]/S)
    Qg=np.zeros(n);np.add.at(Qg,gb,g[:,2]/S)
    Sd=(b[:,2]+1j*b[:,3])/S
    typ=b[:,1].astype(int).copy(); hasg=np.zeros(n,bool);hasg[gb]=1
    typ[(typ==2)&~hasg]=1
    V=b[:,7]*np.exp(1j*np.deg2rad(b[:,8]))
    for i,r in zip(gb,g):
        if typ[i]!=1: V[i]=r[5]*np.exp(1j*np.angle(V[i]))
    pv=np.where(typ==2)[0];pq=np.where(typ==1)[0];pvpq=np.r_[pv,pq]
    Ss=Pg+1j*Qg-Sd
    for it in range(40):
        I=Y@V; mis=V*np.conj(I)-Ss; F=np.r_[mis.real[pvpq],mis.imag[pq]]
        if abs(F).max()<1e-10: break
        dV=sp.diags(V);dI=sp.diags(np.conj(I)) ;dn=sp.diags(V/abs(V))
        dSa=1j*dV@(sp.diags(I)-Y@dV).conj(); dSm=dV@(Y@dn).conj()+dI@dn
        dSa=dSa.tocsr();dSm=dSm.tocsr()
        J=sp.bmat([[dSa[pvpq][:,pvpq].real,dSm[pvpq][:,pq].real],[dSa[pq][:,pvpq].imag,dSm[pq][:,pq].imag]]).tocsc()
        dx=-sl.spsolve(J,F); a=np.angle(V);m=abs(V)
        a[pvpq]+=dx[:len(pvpq)];m[pq]+=dx[len(pvpq):];V=m*np.exp(1j*a)
    ok=abs(F).max()<1e-8
    Sg=V*np.conj(Y@V)+Sd
    return dict(n=n,V=V,Y=Y,f=f,t=t,y=y,tap=tap,Yft=Yft,Ytf=Ytf,hasg=hasg,Sg=Sg,Sd=Sd,Pmax=Pm,ok=ok,base=S,ysh=ysh,num=b[:,0].astype(int),kv=b[:,9])
if __name__=='__main__':
    for nm in sys.argv[1:]:
        try: g=prep(nm)
        except Exception as e: print(nm,'ERR',repr(e)[:80]);continue
        n=g['n'];V=g['V'];f,t=g['f'],g['t']
        # merge parallel branches by directed off-diagonal entry
        O=(sp.csr_matrix((np.r_[g['Yft'],g['Ytf']],(np.r_[f,t],np.r_[t,f])),(n,n))).tocoo()
        # P_i = Re(V_i conj(Y_ij V_j)) = |..| sin(th_ij + phi), phi=atan2(G,B)
        W=V[O.row]*np.conj(O.data*V[O.col]); a=np.arctan2(W.real,-W.imag)  # argument of sin
        aa=abs(np.rad2deg(a)); print(f"{nm:18s} ok={g['ok']} n={n} ng={g['hasg'].sum()} maxa={aa.max():.1f} pct99={np.percentile(aa,99):.1f} n>90:{(aa>=90).sum()} n>70:{(aa>70).sum()} n>45:{(aa>45).sum()} of {len(aa)}")
