#!/usr/bin/env python3
# Small-case tests: fan-in-2 (max,+,-) circuits for maximum spanning trees (sizes, coefficients, errors).
# Notebook export, run top to bottom in one interpreter. Comments inside are in French.

# ── cell 1 · run_d097w7vz401d7v79ryav1xm03t · succeeded ─────────────────────────────────────────────
import numpy as np, itertools, math, json, os
rng = np.random.default_rng(20261218)
out = {}

# ---------- 1. circuit (max,+,-) de fan-in 2 pour l'arbre couvrant maximal ----------
class Circ:
    def __init__(s, nin):
        s.nin=nin; s.g=[('in',i,None) for i in range(nin)]; s.depth=[0]*nin
    def add(s,op,a,b):
        s.g.append((op,a,b)); s.depth.append(1+max(s.depth[a],s.depth[b])); return len(s.g)-1
    def mx(s,a,b): return s.add('max',a,b)
    def pl(s,a,b): return s.add('+',a,b)
    def mi(s,a,b): return s.add('-',a,b)
    def mn(s,a,b): return s.mi(s.pl(a,b), s.mx(a,b))      # min(a,b)=a+b-max(a,b)
    def tree(s,op,xs):
        xs=list(xs)
        while len(xs)>1:
            xs=[op(xs[i],xs[i+1]) if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
        return xs[0]
    def eval(s,w,grad=True):
        m=len(s.g); val=np.empty(m); G=np.zeros((m,s.nin),dtype=np.int64) if grad else None
        for k,(op,a,b) in enumerate(s.g):
            if op=='in': val[k]=w[a];  
            elif op=='+': val[k]=val[a]+val[b]
            elif op=='-': val[k]=val[a]-val[b]
            else: val[k]=max(val[a],val[b])
            if grad:
                if op=='in': G[k,a]=1
                elif op=='+': G[k]=G[a]+G[b]
                elif op=='-': G[k]=G[a]-G[b]
                else: G[k]=G[a] if val[a]>=val[b] else G[b]
        return val,G

def mst_circuit(n):
    E=[(i,j) for i in range(n) for j in range(i+1,n)]; idx={e:k for k,e in enumerate(E)}
    C=Circ(len(E))
    B=[[None]*n for _ in range(n)]
    for (i,j),k in idx.items(): B[i][j]=B[j][i]=k
    r=0
    while (1<<r) < n-1: r+=1                     # chemins de longueur <= 2^r >= n-1
    for _ in range(r):
        N=[[None]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                terms=[B[i][j]]+[C.mn(B[i][k],B[k][j]) for k in range(n) if k!=i and k!=j]
                N[i][j]=N[j][i]=C.tree(C.mx,terms)
        B=N
    taus=[C.tree(C.mx,[B[k][j] for j in range(k)]) for k in range(1,n)]
    o=C.tree(C.pl,taus)
    return C,o,E

def kruskal_max(n,E,w):
    p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    tot=0
    for k in np.argsort(-w):
        a,b=f(E[k][0]),f(E[k][1])
        if a!=b: p[a]=b; tot+=w[k]
    return tot

rows=[]
for n in [3,4,5,6,8,12,16]:
    C,o,E=mst_circuit(n)
    maxerr=0; gmin=0; gmax=0; outok=True
    trials = 200 if n<=8 else 30
    for t in range(trials):
        kind=t%3
        if kind==0: w=rng.normal(size=len(E))
        elif kind==1: w=rng.integers(0,2,size=len(E)).astype(float)      # 0/1, nombreuses égalités
        else: w=rng.integers(-3,4,size=len(E)).astype(float)
        val,G=C.eval(w,grad=(kind==0))
        maxerr=max(maxerr,abs(val[o]-kruskal_max(n,E,w)))
        if kind==0:
            gmin=min(gmin,G.min()); gmax=max(gmax,G.max())
            outok &= set(np.unique(G[o]))<= {0,1} and G[o].sum()==n-1
    ops=[g[0] for g in C.g]
    rows.append(dict(n=n,gates=len(C.g)-C.nin,max_gates=ops.count('max'),plus=ops.count('+'),minus=ops.count('-'),
                     depth=C.depth[o],log2n_sq=round(math.log2(n)**2,2),maxerr=float(maxerr),coef_min=int(gmin),coef_max=int(gmax),out_is_tree=bool(outok),trials=trials))
    print(rows[-1])
out['mst']=rows

# indépendance de l'ordre des sommets : somme_k max_{j<k} b(v_k,v_j), n=6, toutes les permutations
n=6; E=[(i,j) for i in range(n) for j in range(i+1,n)]
bad=0
for t in range(20):
    w=rng.integers(0,4,size=len(E)).astype(float) if t%2 else rng.normal(size=len(E))
    W=np.full((n,n),-np.inf)
    for k,(i,j) in enumerate(E): W[i,j]=W[j,i]=w[k]
    B=W.copy()
    for k in range(n):
        B=np.maximum(B,np.minimum(B[:,[k]],B[[k],:]))
    T=kruskal_max(n,E,w)
    for perm in itertools.permutations(range(n)):
        s=sum(max(B[perm[k],perm[j]] for j in range(k)) for k in range(1,n))
        if abs(s-T)>1e-9: bad+=1
print('ordre des sommets: contre-exemples =',bad,'sur',20*720)
out['order_independence']=dict(n=6,instances=20,perms=720,violations=bad)

# ---------- 2. lemme de scission : profondeur des parties monotones ----------
def rand_circ(nin,m):
    C=Circ(nin)
    for _ in range(m):
        a,b=rng.integers(0,len(C.g),size=2)
        C.add(['max','+','-'][rng.integers(0,3)],int(a),int(b))
    return C
def split_check(C,trials=20):
    # g = g+ - g- ; max(a,b): g+=max(a+ + b-, b+ + a-), g-=a- + b- ; profondeurs
    m=len(C.g); dp=[0]*m; dm=[0]*m; ok=True
    for k,(op,a,b) in enumerate(C.g):
        if op=='in': dp[k]=0; dm[k]=0          # g+ = x, g- = 0 (constante 0 de profondeur 0)
        elif op=='+': dp[k]=1+max(dp[a],dp[b]); dm[k]=1+max(dm[a],dm[b])
        elif op=='-': dp[k]=1+max(dp[a],dm[b]); dm[k]=1+max(dm[a],dp[b])
        else: dp[k]=2+max(dp[a],dm[b],dp[b],dm[a]); dm[k]=1+max(dm[a],dm[b])
    for _ in range(trials):
        w=rng.normal(size=C.nin); vp=np.zeros(m); vm=np.zeros(m); v,_=C.eval(w,grad=False)
        for k,(op,a,b) in enumerate(C.g):
            if op=='in': vp[k]=w[a]
            elif op=='+': vp[k]=vp[a]+vp[b]; vm[k]=vm[a]+vm[b]
            elif op=='-': vp[k]=vp[a]+vm[b]; vm[k]=vm[a]+vp[b]
            else: vp[k]=max(vp[a]+vm[b],vp[b]+vm[a]); vm[k]=vm[a]+vm[b]
        ok &= np.allclose(vp-vm,v,rtol=1e-9,atol=1e-6*max(1,np.abs(vp).max()))
    worst=max((max(dp[k],dm[k])-2*C.depth[k]) for k in range(m))
    return ok,worst
allok=True; worst=-99
for _ in range(300):
    C=rand_circ(5,40); ok,wst=split_check(C); allok&=ok; worst=max(worst,wst)
print('scission: identité g=g+-g- vérifiée:',allok,'; max(prof(g±) - 2 prof(g)) =',worst)
out['split']=dict(circuits=300,identity_ok=bool(allok),max_depth_excess_over_2d=int(worst))

# ---------- 3. ombres de B_n : nombre de sommets d'une projection plane (recherche locale) ----------
def hull_count(P):
    P=np.unique(P,axis=0); P=P[np.lexsort((P[:,1],P[:,0]))]
    if len(P)<3: return len(P)
    def half(pts):
        h=[]
        for p in pts:
            while len(h)>=2 and ( (h[-1][0]-h[-2][0])*(p[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(p[0]-h[-2][0]) )<=0: h.pop()
            h.append(p)
        return h
    lo=half(P.tolist()); up=half(P[::-1].tolist())
    return len(lo)+len(up)-2
shadow=[]
for n in [3,4,5,6,7]:
    perms=np.array(list(itertools.permutations(range(n))))
    ar=np.arange(n)
    def cnt(a,b):
        return hull_count(np.stack([a[ar,perms].sum(1),b[ar,perms].sum(1)],1))
    best=0; R=10**6
    restarts= 30 if n<=6 else 6; steps=400 if n<=6 else 150
    for r in range(restarts):
        a=rng.integers(-R,R,size=(n,n)); b=rng.integers(-R,R,size=(n,n)); c=cnt(a,b)
        for s in range(steps):
            a2=a.copy(); b2=b.copy()
            M=a2 if rng.random()<.5 else b2
            i,j=rng.integers(0,n,2); M[i,j]=rng.integers(-R,R)
            c2=cnt(a2,b2)
            if c2>=c: a,b,c=a2,b2,c2
        best=max(best,c)
    shadow.append(dict(n=n,nfact=math.factorial(n),best_shadow_found=int(best)))
    print(shadow[-1])
out['shadow']=shadow
os.makedirs('piste1b',exist_ok=True)
json.dump(out,open('piste1b/verif_output.json','w'),indent=1)

# ── cell 2 · run_pk7b4pehngh56kgwzvk9shwa4g · succeeded ─────────────────────────────────────────────
import numpy as np, itertools, json
rng=np.random.default_rng(7)
# circuit (max,min,+) aléatoire sur N entrées 0/1 ; simulation par seuils unaires [g>=t], t=1..V_g, V_g=g(1,...,1)
def test(N=6,m=14):
    gates=[('in',i,None) for i in range(N)]
    for _ in range(m):
        a,b=map(int,rng.integers(0,len(gates),2)); gates.append((['max','min','+'][rng.integers(0,3)],a,b))
    V=[]
    for op,a,b in gates:
        V.append(1 if op=='in' else V[a]+V[b] if op=='+' else max(V[a],V[b]) if op=='max' else min(V[a],V[b]))
    ok=True; ngates=0
    for x in itertools.product([0,1],repeat=N):
        val=[]; thr=[]          # thr[k][t-1] = [g_k >= t], calculé avec ET/OU seulement
        for k,(op,a,b) in enumerate(gates):
            if op=='in': val.append(x[a]); thr.append([bool(x[a])])
            elif op=='max':
                val.append(max(val[a],val[b])); thr.append([(t<=V[a] and thr[a][t-1]) or (t<=V[b] and thr[b][t-1]) for t in range(1,V[k]+1)])
            elif op=='min':
                val.append(min(val[a],val[b])); thr.append([thr[a][t-1] and thr[b][t-1] for t in range(1,V[k]+1)])
            else:
                val.append(val[a]+val[b])
                T=[]
                for t in range(1,V[k]+1):
                    r=False
                    for i in range(0,t+1):       # [a>=i] et [b>=t-i], avec [.>=0]=vrai
                        if i<=V[a] and t-i<=V[b]:
                            r = r or ((i==0 or thr[a][i-1]) and (t-i==0 or thr[b][t-i-1]))
                    T.append(r)
                thr.append(T)
            ok &= all(thr[k][t-1]==(val[k]>=t) for t in range(1,V[k]+1))
    return ok,max(V)
res=[test() for _ in range(200)]
print('circuits:',len(res),'tous corrects:',all(r[0] for r in res),'V max rencontré:',max(r[1] for r in res))
d=json.load(open('piste1b/verif_output.json')); d['threshold_simulation']=dict(circuits=len(res),all_ok=bool(all(r[0] for r in res)),Vmax=int(max(r[1] for r in res)))
json.dump(d,open('piste1b/verif_output.json','w'),indent=1)

