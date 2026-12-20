"""Des signatures projectives sans repères à deux systèmes affines.
Signes positifs pour les variables, négatifs pour les compléments. Indices à partir de un.
"""
from array import array
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import networkx as nx
import verifier_signatures_projectives as code

class Forme(Exception):pass
class Vide(Exception):pass

def exige(v):
    if not v:raise Forme

def lire(C,modele):
    return all(any(modele[abs(a)]==(a>0) for a in c) for c in C)

def reduire(C,rep):
    out=set()
    for c in C:
        D=set()
        for a in c:
            t=rep[a]
            if type(t) is bool and t:break
            if type(t) is bool:continue
            if -t in D:break
            D.add(t)
        else:
            if not D:raise Vide
            out.add(tuple(sorted(D,key=abs)))
    return sorted(out)

def clauses(C,i):
    return [tuple(a for a in c if a!=-i) for c in C if i not in c]

def petit(C,U):
    # Enumération sur au plus 31 bits. On s'arrête dès le deuxième témoin.
    def rec(C,S,aff):
        if not S:
            if not C:yield aff
            return
        if C:
            t=min(C,key=len)
            if not t:return
            a=t[0]
            options=(a,) if len(t)==1 else (a,-a)
        else:
            a=min(S)
            options=(a,-a)
        for j in options:
            yield from rec(clauses(C,j),S-{abs(j)},{**aff,abs(j):int(j>0)})
    it=rec(C,set(U),{})
    x=next(it,None)
    if x is None:raise Vide
    exige(next(it,None) is None)
    return x

def litteraux(n,valeurs,zone=None):
    d={}
    for i in range(1,n+1) if zone is None else zone:
        if i in valeurs:
            d[i]=bool(valeurs[i]);d[-i]=not valeurs[i]
        else:
            d[i]=i;d[-i]=-i
    return d

def composantes(n,fixes,partiel,zone=None):
    G=nx.DiGraph()
    for c in partiel:
        if len(c)==2:
            a,b=c
            G.add_edge(-a,b);G.add_edge(-b,a)
    r=litteraux(n,fixes,zone)
    for S in nx.strongly_connected_components(G):
        j=min(S,key=abs)
        if -j in S:raise Vide
        for a in S:r[a]=j
    u={}
    for c in reduire(partiel,r):
        if len(c)!=1:continue
        j=c[0]
        if u.setdefault(abs(j),j>0)!=(j>0):raise Vide
    for i in range(1,n+1) if zone is None else zone:
        j=r[i]
        if type(j) is not bool and abs(j) in u:
            r[i]=u[abs(j)]==(j>0);r[-i]=not r[i]
    return r

def gauss(q,equations,n):
    piv={}
    for row,t in equations:
        d={j:x%q for j,x in row.items() if x%q}
        while d:
            j=min(d)
            a=d[j]
            if j not in piv:
                b=pow(a,-1,q)
                piv[j]=({i:x*b%q for i,x in d.items()},t*b%q)
                break
            c,f=piv[j]
            t=(t-a*f)%q
            for i,v in c.items():
                x=(d.get(i,0)-a*v)%q
                if x:d[i]=x
                else:d.pop(i,None)
        else:
            if t%q:return None
    r=[0]*n
    for j in sorted(piv,reverse=True):
        c,f=piv[j]
        r[j]=(f-sum(r[i]*a for i,a in c.items()))%q
    return r

def dot(a,b,q):return sum(i*j for i,j in zip(a,b))%q

def table_affine(q,ok):
    if not ok:raise Vide
    U=list(product(range(q),repeat=3))
    x0=next(iter(ok))
    eq=[(a,dot(a,x0,q)) for a in U if any(a) and all(dot(a,w,q)==dot(a,x0,q) for w in ok)]
    exige(ok=={w for w in U if all(dot(a,w,q)==b for a,b in eq)})
    return eq

def fusion(C):
    voisins=defaultdict(list)
    for i,c in enumerate(C):
        exige(len(c)==3)
        for a in c:voisins[abs(a)].append(i)
    morts=set();lectures={};R=[]
    for h,v in voisins.items():
        if len(v)!=2:continue
        i,j=v
        exige(i not in morts and j not in morts)
        if h not in C[i]:i,j=j,i
        exige(h in C[i] and -h in C[j])
        D=tuple(a for a in C[i]+C[j] if abs(a)!=h)
        exige(len(set(map(abs,D)))==4)
        R.append(D);lectures[h]=D[:2];morts.update(v)
    exige(len(R)>=2)
    return [c for i,c in enumerate(C) if i not in morts]+R,lectures

def bras(q,groupes,T):
    P=groupes[q]
    equations=[]
    for (p,I),interdits in T.items():
        if p!=q:continue
        ok=set(product(range(q),repeat=3))-interdits
        try:eq=table_affine(q,ok)
        except Vide:return None
        for a,b in eq:equations.append((dict(zip(I,a)),b))
    return gauss(q,equations,len(P))

def reconnaitre(C,lecture=bras):
    R,lectures=fusion(C)
    intersection=set.intersection(*(set(c) for c in R if len(c)==4))
    exige(len(intersection)==1)
    z=-next(iter(intersection))
    groupes={2:[],3:[]}
    numero={};reste=[]
    for c in R:
        if z in c or -z in c:
            q=2 if z in c else 3
            J=[a for a in c if abs(a)!=abs(z)]
            exige(len(J)==q)
            for i,j in enumerate(J):
                exige(abs(j) not in numero)
                numero[abs(j)]=(q,len(groupes[q]),i,j)
            groupes[q].append(J)
        else:reste.append(c)
    exige(all(groupes.values()))
    T=defaultdict(set)
    for c in reste:
        exige(all(abs(a) in numero and numero[abs(a)][3]==-a for a in c))
        t=sorted(numero[abs(a)] for a in c)
        exige(len({p for p,*_ in t})==1 and len({j for p,j,i,a in t})==3)
        T[t[0][0],tuple(j for p,j,i,a in t)].add(tuple(i for p,j,i,a in t))
    S={q:lecture(q,groupes,T) for q in (2,3)}
    st=(len(C),len(groupes[2]),len(groupes[3]),len(T),S[2] is not None,S[3] is not None)
    q=next((p for p in (2,3) if S[p] is not None),None)
    if q is None:return None,st
    x={abs(z):int((q==3)==(z>0))}
    for a,(p,j,i,t) in numero.items():
        x[a]=int((p==q and S[q][j]==i)==(t>0))
    for h,c in lectures.items():
        x[h]=int(not any(x[abs(a)]==(a>0) for a in c))
    assert lire(C,x)
    return x,st

def candidats(H,addition):
    vus=set()
    for U in combinations(sorted(H),5):
        S={0}
        for v in U:
            if v in S:break
            S=S|{addition(u,v) if u else v for u in S}
        else:
            a=frozenset(S-{0})
            if len(a)==31 and a not in vus:
                yield a
                vus.add(a)

def prolonger(n,r,x):
    return {i:int(j) if type(j) is bool else int(x[abs(j)]==(j>0))
            for i in range(1,n+1) for j in (r[i],)}

def resultat(n,r,C,lecture=bras):
    # La seconde condensation absorbe les copies dont la troisième position a été forcée au zéro.
    zone={j for j in r.values() if type(j) is not bool and j>0}
    t=composantes(n,{},C,zone)
    r=type(r)({j:(a if type(a) is bool else t[a]) for j,a in r.items()})
    C=reduire(C,t)
    U={j for j in r.values() if type(j) is not bool and j>0}
    exige(U=={abs(a) for c in C for a in c})
    x,st=reconnaitre(C,lecture)
    return ('NON',None,st) if x is None else ('OUI',prolonger(n,r,x),st)

def brut(n,F,lecture=bras):
    # F doit être réitérable et représenter une ligne signée sur chaque triplet de la géométrie.
    # Les règles sur les clauses restent sûres si les indices ne permettent pas cette identification.
    deg=[0]*(n+1)
    for c in F:
        for i in c:
            if i>0:deg[i]+=1
    H={i for i in range(1,n+1) if min(deg[i],(n-1)//2-deg[i])*64>=n}
    if len(H)>192:return 'INCONNU',None,None
    somme={}
    for a,b,c in F:
        i,j,l=abs(a),abs(b),abs(c)
        if i in H or j in H or l in H:
            for u,v,w in ((i,j,l),(i,l,j),(j,l,i)):
                if u in H or v in H:somme[min(u,v),max(u,v)]=w
    try:
        for W in candidats(H,lambda i,j:somme[min(i,j),max(i,j)]):
            try:
                petits=[];bord=[]
                for c in F:
                    i,j,k=map(abs,c)
                    a=(i in W)+(j in W)+(k in W)
                    if a==3:petits.append(c)
                    elif a:bord.append(c)
                exige(len(petits)==155)
                fixes=petit(petits,W)
                r=composantes(n,fixes,reduire(bord,litteraux(n,fixes)))
                C=reduire(F,r)
                v,x,st=resultat(n,r,C,lecture)
                if x is not None:assert lire(F,x)
                return v,x,st
            except Forme:continue
    except Vide:return 'NON',None,None
    return 'INCONNU',None,None

class Zeros(dict):
    # Seuls les points non encore forcés ont une entrée explicite.
    def __missing__(self,j):return j<0

def par_classes(n,M,W):
    # Après le sous-espace W forcé nul, chaque contrainte binaire induite par W
    # a ses deux extrémités dans une même classe. Ne matérialiser qu'une classe à la fois.
    owner=array('I',[0])*(n+1)
    for i in range(1,n+1):
        if i in W or owner[i]:continue
        owner[i]=i
        for w in W:owner[i^w]=i
    groupes=defaultdict(list)
    for c in M.values():
        u,v,w=c
        if abs(u) not in W and abs(v) not in W and abs(w) not in W:continue
        if any(-j in W for j in c):continue
        t=tuple(j for j in c if abs(j) not in W)
        if not t:raise Vide
        exige(len(t)==2 and owner[abs(t[0])]==owner[abs(t[1])])
        groupes[owner[abs(t[0])]].append(t)
    rep=Zeros()
    for i in range(1,n+1):
        if i!=owner[i]:continue
        zone=[i]+[i^w for w in W]
        r=composantes(n,{},groupes.pop(i,[]),zone)
        for j in zone:
            if type(r[j]) is bool:exige(not r[j])
            else:rep[j]=r[j];rep[-j]=r[-j]
    return rep

def compact(k,M,lecture=bras):
    # M donne toutes les exceptions à un fond négatif, indices canoniques.
    n=2**k-1
    occ=Counter(i for c in M.values() for i in c if i>0)
    H={i for i,d in occ.items() if min(d,(n-1)//2-d)*64>=n}
    if len(H)>192:return 'INCONNU',None,None
    try:
        for W in candidats(H,lambda i,j:i^j):
            try:
                petits=[]
                for i,j in combinations(sorted(W),2):
                    if i^j>j:petits.append(M.get((i,j,i^j),(-i,-j,-(i^j))))
                fixes=petit(petits,W)
                exige(not any(fixes.values()))
                r=par_classes(n,M,W)
                actifs=sorted(i for i in r if i>0)
                U=set(actifs)
                implicites=[(-a,-b,-(a^b)) for a,b in combinations(actifs,2)
                            if a^b>b and a^b in U and (a,b,a^b) not in M]
                C=reduire(M.values(),r)+reduire(implicites,r)
                v,x,st=resultat(n,r,C,lecture)
                if x is not None:assert lire(M.values(),x) and lire(implicites,x)
                return v,x,st
            except Forme:continue
    except Vide:return 'NON',None,None
    return 'INCONNU',None,None

def source(G,b2,b3):
    A=iter(range(2,10**9))
    F=[];s=1
    inc=defaultdict(list)
    for e,(i,j) in enumerate(G):
        inc[i].append((e,1));inc[j].append((e,-1))
    for q,b in ((2,b2),(3,b3)):
        bits=[[next(A) for _ in range(q)] for _ in G]
        for B in bits:
            if q==2:F.append((s,*B))
            else:
                h=next(A)
                F.extend([(-s,B[0],h),(-s,B[0],h),(-h,B[1],B[2])])
        for i,J in inc.items():
            assert len(J)==3
            for x in product(range(q),repeat=3):
                if dot(x,[a for e,a in J],q)!=b[i]:
                    F.append(tuple(-bits[e][y] for (e,a),y in zip(J,x)))
    return F

def masque(F,r):
    nom={i:r.choice((-1,1))*i for i in {abs(i) for c in F for i in c}}
    F=[tuple(nom[abs(v)]*(1 if v>0 else -1) for v in c) for c in F]
    r.shuffle(F)
    return [tuple(r.sample(t,3)) for t in F]

def court(F):
    # Deux blocs tricolores des tailles 6 et 13 dans 4 et 6 dimensions.
    U=[(0,0),(7,10),(1,15),(12,8),(3,6),(9,11)]
    V=[(0,0),(6,46),(39,59),(37,52),(10,50),(53,33),(16,58),(14,24),
       (60,11),(62,7),(54,21),(41,48),(49,43)]
    P=[(i*64+a,j*64+b) for i,j in U for a,b in V]
    assert len(F)<=len(P)
    X,Y,Z=[{q[i] for q in [(a,b,a^b) for a,b in P]} for i in range(3)]
    assert sum(a^b in Z for a,b in product(X,Y))==len(P)==len(X)==len(Y)==len(Z)
    M={}
    def ecrire(c):
        t=code.support(c)
        assert t not in M and t[0]^t[1]==t[2]
        M[t]=c
    for c in code.coeur():ecrire(c)
    copies=defaultdict(list)
    for c,(i,j) in zip(F,P):
        u,v=i+1024,j+2048
        T=u,v,u^v
        for a,b in zip(c,T):copies[abs(a)].append(b)
        ecrire(tuple(b if a>0 else -b for a,b in zip(c,T)))
    actifs={v for B in copies.values() for v in B}
    for G in copies.values():
        assert len(G)>=3
        for u,v in zip(G,G[1:]+G[:1]):
            assert u^v not in actifs
            ecrire((-u,v,u^v))
    for i in range(32,4096,32):
        fixes=[j for j in range(i,i+32) if j not in actifs]
        assert len(fixes)>=4
        for u,v in zip(fixes,fixes[1:]+fixes[:1]):ecrire((-u,v,u^v))
        a,b=fixes[0],fixes[2]
        ecrire((-a,-b,a^b))
    return 12,M

class Table:
    def __init__(self,k,M,r):
        n=2**k-1
        noms=[r.choice((-1,1))*i for i in range(1,n+1)]
        r.shuffle(noms)
        v=[0]+noms
        s={c:tuple(v[abs(i)]*(1 if i>0 else -1) for i in d) for c,d in M.items()}
        A=self.v=array('h')
        for a,b,c in code.lignes(k):
            t=s.get((a,b,c))
            if t is None:t=(-v[a],-v[b],-v[c])
            A.extend(t)
        assert len(A)==n*(n-1)//2
    def __iter__(self):
        a=iter(self.v)
        return zip(a,a,a)

def essais_complets():
    G=[(0,1)]*3
    r=Random(625)
    for i,j in product((0,1),repeat=2):
        F=masque(source(G,[i,0],[j,0]),r)
        k,M=court(F)
        v,x,st=compact(k,M)
        assert (v,st[-2:])==('NON' if i and j else 'OUI',(not i,not j))
        assert compact(k,{t:c for t,c in M.items() if max(c)>0})[::2]==(v,st)
        print('Blocs tricolores',i,j,v,st,flush=True)
        if i:
            T=Table(k,M,r)
            n=2**k-1
            w,y,st2=brut(n,T)
            assert w==v and st2==st
            print('Table entière',n,len(T.v)//3,w,st2,flush=True)
    k,M,_=code.codage(F)
    v,x,st=compact(k,M)
    assert v=='NON' and st[-2:]==(False,False)
    print('Constructeur du carnet',2**k-1,len(M),v,st,flush=True)

def essais_flux():
    r=Random(813)
    c=Counter()
    for nombre in (2,4,10,20,60):
        for j in range(12):
            G=[]
            for _ in range(3):
                G.extend(enumerate(r.sample(range(nombre,2*nombre),nombre)))
            B=nx.Graph(G)
            while not nx.is_connected(B):
                G=G[:2*nombre]+list(enumerate(r.sample(range(nombre,2*nombre),nombre)))
                B=nx.Graph(G)
            b=[]
            for q in (2,3):
                f=[r.randrange(q) for i in range(2*nombre-1)]
                f.append((int(j%(2 if q==2 else 4)>=(1 if q==2 else 2))-sum(f))%q)
                b.append(f)
            F=masque(source(G,*b),r)
            C=reduire(F,litteraux(max(abs(i) for t in F for i in t),{}))
            x,st=reconnaitre(C)
            signes=tuple(sum(f)%q==0 for q,f in zip((2,3),b))
            assert st[-2:]==signes and (x is not None)==any(signes)
            c[signes]+=1
    print('60 paires de flux, avant le remplissage projectif',dict(c),flush=True)

def essais_tables():
    # Comparaison de la détection affine aux sous-espaces translatés de dimension 0,1,2 ou 3.
    r=Random(777)
    for q in (2,3):
        U=list(product(range(q),repeat=3))
        tests=[]
        if q==3:tests=[{a for a in U if r.getrandbits(1)} for _ in range(50)]
        if q==2:tests=[{a for j,a in enumerate(U) if mask>>j&1} for mask in range(256)]
        for a in U[1:]:
            for b in range(q):tests.append({x for x in U if dot(a,x,q)==b})
        val=Counter()
        for ok in tests:
            if not ok:continue
            u0=next(iter(ok))
            conv=all(tuple((x[i]+y[i]-u0[i])%q for i in range(3)) in ok
                     for x in ok for y in ok)
            try:
                eq=table_affine(q,ok)
                val['affines']+=1
                assert conv
                x=gauss(q,[(dict(enumerate(a)),b) for a,b in eq],3)
                assert tuple(x) in ok
            except Forme:
                val['hors classe']+=1
                assert not conv
        print('Table',q,dict(val),flush=True)

def essais_limites():
    # Une table qui exclut cinq des huit mots échappe à la lecture affine.
    G=[(0,1)]*3
    F=source(G,[1,0],[1,0])
    # Les trois clauses d'activation binaire occupent les positions 0,1,2.
    # Les clauses d'interdiction 3..10 contiennent les huit mots. En conserver sept
    # donne une table singleton affine, en conserver six une droite, cinq un trou.
    for keep in (5,6,7,8):
        A=F[:3+keep]+F[11:]
        # Garantir tous les groupes malgré la suppression de trois clauses.
        A=A+F[:3]*2
        C=reduire(A,litteraux(20,{}))
        try:
            x,st=reconnaitre(C)
            assert keep!=5 and ((x is not None)==(keep<8))
        except Forme:assert keep==5
    print('Trois mots binaires admis, abstention. Deux ou un, OUI. Aucun, NON.',flush=True)

if __name__=='__main__':
    essais_tables()
    essais_limites()
    essais_flux()
    essais_complets()
