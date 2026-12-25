"""Contrôles des implications conditionnelles par alternance."""
from itertools import product
from random import Random
from collections import Counter
from correlations_par_alternance import resoudre_nae,depuis_mesures,reduire,signe,satisfait,affine
from verifier_obstacle_paires import garde, coder, fano, compiler
from verifier_totaux_et_couplage import correct

def melanger(n,B,r):
    perm=list(range(n))
    r.shuffle(perm)
    eps=[r.choice((-1,1)) for _ in perm]
    out=[]
    for p,row,c in B:
        s=r.choice((-1,1))
        a=[(perm[i],t*eps[i]*s) for i,t in row]
        r.shuffle(a)
        out.append((p,a,s*(c-sum(t for i,t in row if eps[i]<0))%p))
    r.shuffle(out)
    return out

def appels():
    r=Random(87)
    for n,B,v in [(13,coder(garde(),7),'OUI'),(14,fano(),'NON')]:
        for _ in range(10):
            L=melanger(n,B,r)
            w,x,st=depuis_mesures(n,L)
            assert v==w
            if x is not None:assert correct(x,L)
        print(n,v,st)
    nb=Counter()
    combine=Counter()
    for _ in range(400):
        n=r.randrange(3,10)
        C=[tuple(i*r.choice((1,-1)) for i in r.sample(range(1,n+1),3)) for j in range(r.randrange(1,18))]
        R,u,st=reduire(C)
        ok=False
        for mot in product((1,-1),repeat=n-1):
            x=dict(enumerate((1,)+mot,1))
            bon=satisfait(C,x)
            invariant=R is not None and all(x[i]==signe(u.lire(i))*x[abs(u.lire(i))] for i in x)
            assert bon==(invariant and satisfait(R,x))
            ok|=bon
        v,x,st=resoudre_nae(C)
        assert v=='INCONNU' or (v=='OUI')==ok
        nb[v]+=1
        v,x,st=resoudre_nae(C,lambda R: affine(R,True))
        assert v=='INCONNU' or (v=='OUI')==ok
        combine[v]+=1
    print('400 tables NAE, tous les mots contrôlés',nb,'avec voisinages',combine)

def echelle(ports,d,depart):
    """C_{2d} et diamètres. d pair. Opposer deux commandes est impossible."""
    assert len(ports)==3 and d%2==0 and d>=2
    v=lambda i:depart+i%(2*d)
    return ([(ports[i%2],v(i),v(i+1)) for i in range(2*d)]
           +[(ports[2],v(i),v(i+d)) for i in range(d)])

def cascade(d,h,non):
    """La deuxième commande d'une couche est divisée en deux commandes de la couche précédente."""
    C=[]
    n=0
    def neuf():
        nonlocal n
        n+=1
        return n
    a,b,c=neuf(),neuf(),neuf()
    for k in range(h):
        if k:
            l,r=a,b
            a,b=neuf(),neuf()
            # Le groupe (l,r) porte la troisième couleur. Le nouveau couple est (a,b).
            c=l
        T=echelle((a,b,c),d,n+1)
        if k:
            for j in range(2*d,3*d,2):
                _,u,v=T[j]
                T[j]=r,u,v
        n+=2*d
        C.extend(T)
    if non:
        # Ajouter un NAE sur deux sorties et la commande fusionnée de la couche précédente.
        C.append((a,b,c))
    return n,C

def essais_cascades():
    r=Random(1107)
    for d,h in ((2,1),(8,5),(16,7),(128,1),(1024,1)):
        for non in (False,True):
            n,C=cascade(d,h,non)
            B=coder([[(i-1,1) for i in row] for row in C],n)
            N=n+len(B)
            B=melanger(N,B,r)
            v,x,st=depuis_mesures(N,B)
            assert v==('NON' if non else 'OUI')
            assert non or correct(x,B)
            print('échelle',d,h,'bits',N,'mesures',len(B),v,'tours',st.get('tours'), 'retraits',st.get('retraits'))

def tester_affine():
    r=Random(873)
    for C in ([(1,2,-3)],[(1,1,1),(-1,-1,-1)],list(product((1,-1),repeat=3))):
        n,B=compiler(C)
        L=melanger(n,B,r)
        v,x,st=depuis_mesures(n,L,affine)
        print('liaison affine',len(C),n,v,st)
        assert v==('OUI' if len(C)==1 else 'NON')
        if x is not None:assert correct(x,L)

if __name__=='__main__':
    appels()
    essais_cascades()
    tester_affine()
