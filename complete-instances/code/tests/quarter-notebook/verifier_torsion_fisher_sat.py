"""Deux anneaux positifs NAE, leur holonomie et les zéros de Fisher.
La recherche d'un modèle ne reçoit que les triplets. Les matrices servent à l'analyse.
"""
from collections import Counter
from itertools import product,combinations
from random import Random
from verifier_quotient_apres_horn import Liens

MATCH=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
SIGNES=list(product((0,1),repeat=2))

def anneau(n,twist,graine=0):
    assert n>=1
    m=n+1
    suivants=iter(range(2*m,15*n+18))
    clauses=[]
    def fano(a,b,c):
        v=[next(suivants) for _ in range(4)]
        for k,r in enumerate((a,b,c)):
            clauses.extend((r,v[i],v[j]) for i,j in MATCH[k])
    for h in range(m):
        a,b=next(suivants),next(suivants)
        for k,e in enumerate((a,b)):
            dest=2*(h+1)+k if h<n else k^twist
            fano(2*h+k,dest,e)
        if h<n:
            u,x,y=[next(suivants) for _ in range(3)]
            clauses.extend([(a,u,x),(b,u,y)])
        else:
            c,d=next(suivants),next(suivants)
            fano(b,c,d)
            clauses.append((a,c,d))
    assert next(suivants,None) is None
    r=Random(graine)
    p=list(range(15*n+18))
    r.shuffle(p)
    t=[tuple(p[i] for i in r.sample(c,3)) for c in clauses]
    r.shuffle(t)
    return t


def detecter_cellules(t):
    nb=1+max(max(c) for c in t)
    occ=Counter(i for c in t for i in c)
    adj=[set() for _ in range(nb)]
    ref={}
    for l,c in enumerate(t):
        for i,j in combinations(c,2):
            if j in adj[i]:return None
            adj[i].add(j)
            adj[j].add(i)
            ref[i,j]=ref[j,i]=(l,sum(c)-i-j)
    # Les quatre sommets intérieurs d'une pièce occupent chacun trois lignes.
    caches=set()
    blocs=[]
    liens=Liens(nb)
    for i in range(nb):
        if occ[i]!=3:continue
        voisins=sorted(j for j in adj[i] if j>i and occ[j]==3)
        for trio in combinations(voisins,3):
            q=(i,)+trio
            if any(k not in adj[j] for j,k in combinations(trio,2)):continue
            u=[ref[q[a],q[b]] for a,b in combinations(range(4),2)]
            lignes={l for l,_ in u}
            bord={x for _,x in u}
            if len(lignes)!=6 or len(bord)!=3 or bord.intersection(q):continue
            if any(u[j][1]!=u[5-j][1] for j in range(3)):continue
            if lignes.intersection(caches):return None
            caches.update(lignes)
            a,b,c=sorted(bord)
            liens.lier(a,b,1)
            liens.lier(a,c,1)
            blocs.append((q,a))
    return nb,occ,caches,liens,blocs


def resoudre(t):
    lu=detecter_cellules(t)
    if lu is None:return 'INCONNU',None,{}
    nb,occ,caches,liens,blocs=lu
    stats={'blocs':len(blocs)}
    reste=[]
    for i,cl in enumerate(t):
        if i in caches:continue
        racines={liens.lire(j)[0] for j in cl}
        if len(racines)==1:return 'NON',None,stats
        reste.append(cl)
    # Les deux littéraux égaux d'un triplet imposent le signe du troisième.
    for cl in reste:
        mots={liens.lire(j) for j in cl}
        if len(mots)==1:return 'NON',None,stats
        if len(mots)==2:
            (a,u),(b,v)=mots
            try:liens.lier(a,b,-u*v)
            except ValueError:return 'NON',None,stats
    # Une feuille privée assure sa clause indépendamment des autres choix.
    feuilles=[]
    for cl in reste:
        mots={liens.lire(j) for j in cl}
        if len({a for a,_ in mots})<len(mots):continue
        i=next((x for x in cl if occ[x]==1),None)
        if i is None:return 'INCONNU',None,stats
        feuilles.append((i,next(x for x in cl if x!=i)))
    y=[liens.lire(i)[1] for i in range(nb)]
    for i,j in feuilles:y[i]=-y[j]
    for q,a in blocs:
        for i in q:y[i]=-y[a]
    if not all(len({y[i] for i in c})==2 for c in t):return 'INCONNU',None,stats
    return 'OUI',y,stats


def fano(z,a,b,c):
    return sum(z**sum(u[i]==u[j]==s for s,p in zip((a,b,c),MATCH) for i,j in p)
               for u in product((0,1),repeat=4))


def matrices():
    import sympy as sp
    z=sp.Symbol('z')
    g=z**6+4*z**3+6*z+5
    h=z**4+5*z**2+10*z
    for a,b,c in product((0,1),repeat=3):
        assert sp.expand(fano(z,a,b,c)-(g if a==b==c else h))==0
    assert sp.expand(g-h-(z-1)**2*(z+1)*(z**3+z**2+z+5))==0
    d=(4+(1+z)**2,4*(1+z))
    j=(z*g+3*h,g+(z+2)*h)
    for a,b in SIGNES:
        reel=sum(z**(int(a==u==x)+int(b==u==y)) for u,x,y in product((0,1),repeat=3))
        assert sp.expand(reel-d[a^b])==0
        reel=sum(z**int(a==c==e)*fano(z,b,c,e) for c,e in SIGNES)
        assert sp.expand(reel-j[a^b])==0
    def G(x,y,a):
        return g if x==y==a else h
    def terme(p,q,d):
        return sp.expand(sum(G(p[0],q[0],a)*G(p[1],q[1],b)*d[a^b] for a,b in SIGNES))
    R=sp.Matrix(4,4,lambda i,k:int(SIGNES[i]==SIGNES[k][::-1]))
    v=sp.Matrix([0,1,-1,0])
    def bloc(d):
        M=sp.Matrix(4,4,lambda i,k:terme(SIGNES[i],SIGNES[k],d))
        tau=sp.expand((g-h)*((g+h)*d[1]+2*h*d[0]))
        assert (M*v-tau*v).applyfunc(sp.expand)==sp.zeros(4,1)
        assert R*M==M*R and sp.eye(4)-R==v*v.T
        assert sp.diff(tau,z,2).subs(z,1)>0
        assert tau.subs(z,1)==sp.diff(tau,z).subs(z,1)==0
        return M,tau
    T,t=bloc(d)
    U,u=bloc(j)
    assert T.subs(z,0)==sp.diag(125,100,100,125)
    assert U.subs(z,0)==sp.diag(0,125,125,0)
    assert U[0,0].diff(z).subs(z,0)==1375 and U[1,2].diff(z).subs(z,0)==0
    assert T[1,2].diff(z).subs(z,0)==0
    assert (T[1,1].diff(z).subs(z,0),U[1,1].diff(z).subs(z,0))==(840,950)
    print('Valeurs des deux autres dérivées',T[1,1].diff(z).subs(z,0),U[1,1].diff(z).subs(z,0))
    for n in range(1,6):
        L=sp.eye(4)
        for _ in range(n):L=(L*T).applyfunc(sp.expand)
        L=(L*U).applyfunc(sp.expand)
        a,b=L.trace(),(L*R).trace()
        assert sp.expand(a-b-2*t**n*u)==0
        assert a.subs(z,1)==b.subs(z,1)==2**(15*n+18)
        assert a.subs(z,0)==250*100**n and b.subs(z,0)==0
        assert b.diff(z).subs(z,0)==2750*125**n
        print(n,'ell',2*n+2,'modèles',a.subs(z,0),'un défaut, tordu',b.diff(z).subs(z,0))
    return z,T,U,R


def controles_fisher(z,T,U,R):
    import sympy as sp
    for n in (10,30,80,150):
        e=sp.Rational(4,5)**n/11
        # Calcul exact des signes après multiplication par des dénominateurs positifs.
        def mesure(mult):
            x=mult*e
            P=sp.Matrix((x.q**14*T.subs(z,x)).applyfunc(sp.cancel))
            Q=sp.Matrix((x.q**19*U.subs(z,x)).applyfunc(sp.cancel))
            a=P**n*Q
            return a.trace(),(a*R).trace(),x.q**(14*n+19)
        p,q,r=mesure(1)
        print(n,'ratio tordu/droit',float(q/p),'proba zéro',float(250*100**n*r/p))
        if n>=30:
            assert mesure(sp.Rational(-9,10))[0]>0
            assert mesure(sp.Rational(-11,10))[0]<0


if __name__=='__main__':
    for n in (1,2,3,7,30,257,4096):
        for twist in (0,1):
            t=anneau(n,twist,2004+n+twist)
            assert len(t)==14*n+19 and max(Counter(i for c in t for i in c).values())<=4
            etat,y,s=resoudre(t)
            assert s['blocs']==2*n+3 and etat==('OUI' if not twist else 'NON')
        print('Deux verdicts exacts',n,15*n+18,'bits',len(t),'triplets')
    controles_fisher(*matrices())
