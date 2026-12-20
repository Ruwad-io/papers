"""Une 3-CNF devient une signature des lignes {u,v,u XOR v}, sans changer le nombre de mots.
Un littéral i est vrai si le bit i vaut un. Un littéral -i est vrai s'il vaut zéro.
"""
from itertools import combinations, product
from random import Random
from collections import Counter, defaultdict

COEUR='10450110065165210235223221616262125431436330346234255336660360114146565024316003003564234114420122165233263606662310533306250200302163436304036043166435525'

def lignes(k):
    for a,b in combinations(range(1,1<<k),2):
        c=a^b
        if c>b:yield a,b,c

def coeur():
    return [tuple(i if (int(h)>>j)&1 else -i for j,i in enumerate(t))
            for t,h in zip(lignes(5),COEUR,strict=True)]

def evaluer(c,x):
    return any(x[abs(i)]^(i<0) for i in c)

def compter(F,I):
    """Référence complète avec propagation. Aucune hypothèse de coût polynomial."""
    if not F:return 1<<len(I)
    ligne=min(F,key=len)
    if not ligne:return 0
    j=ligne[0]
    def fixer(v):
        return compter([tuple(a for a in c if a!=-v) for c in F if v not in c],I-{abs(v)})
    return fixer(j)+(0 if len(ligne)==1 else fixer(-j))

def support(c):
    return tuple(sorted(map(abs,c)))

def codage(F):
    """Aucune répétition de variable dans une clause. Variables d'entrée = variables employées."""
    assert F and all(len(c)==3 and len(set(map(abs,c)))==3 and 0 not in c for c in F)
    nombre=Counter(abs(i) for t in F for i in t)
    # Donner au moins trois positions à chaque variable pour l'implication cyclique.
    G=F if min(nombre.values())>=3 else F*3
    r=(len(G)-1).bit_length()
    k=5+2+2*r
    marques={}
    def ecrire(c):
        a,b,j=support(c)
        assert a>0 and a^b==j and (a,b,j) not in marques
        marques[a,b,j]=tuple(sorted(c,key=abs))
    for c in coeur():ecrire(c)
    copies=defaultdict(list)
    for i,cl in enumerate(G):
        A=((1<<(2*r)) | (i<<r))<<5
        B=((2<<(2*r)) | i)<<5
        T=A,B,A^B
        for v,h in zip(cl,T):copies[abs(v)].append(h)
        ecrire(tuple(s if v>0 else -s for s,v in zip(T,cl)))
    signaux={j for liste in copies.values() for j in liste}
    assert len(signaux)==3*len(G)
    for cas in copies.values():
        for u,v in zip(cas,cas[1:]+cas[:1]):
            w=u^v
            assert w not in signaux and w>=32
            ecrire((-u,v,w))
    for debut in range(32,1<<k,32):
        fixes=[i for i in range(debut,debut+32) if i not in signaux]
        for u,v in zip(fixes,fixes[1:]+fixes[:1]):
            w=u^v
            assert 0<w<32
            ecrire((-u,v,w))
        i,j=fixes[0],fixes[2]
        ecrire((-i,-j,i^j))
    return k,marques,dict(copies)

def generer(k,marques):
    for t in lignes(k):yield marques.get(t,tuple(-v for v in t))

def relever(k,copies,x):
    z=[0]*(1<<k)
    for i,g in copies.items():
        for j in g:z[j]=x[i]
    return z

def verifier():
    T=coeur()
    assert len(T)==155 and compter(T,set(range(1,32)))==1
    assert all(evaluer(c,[0]*32) for c in T)
    print('Sous-espace de 31 points, 155 lignes, unique modèle nul.')
    r=Random(1707)
    for j in range(20):
        I=range(1,6)
        F=[tuple(i*r.choice((1,-1)) for i in r.sample(list(I),3)) for _ in range(5+j%3)]
        k,M,copies=codage(F)
        U={v for js in copies.values() for v in js}
        internes={t for t in M if set(t)<=U}
        assert len(internes)==len(U)//3
        assert internes=={(a,b,a^b) for a,b in combinations(sorted(U),2) if a^b>b and a^b in U}
        assert all(t==support(c) and t[0]^t[1]==t[2] for t,c in M.items())
        # Après fixation des constantes forcées, relire toutes les clauses spéciales touchant les signaux.
        libres=[c for t,c in M.items() if not U.isdisjoint(t)]
        for w in product((0,1),repeat=len(copies)):
            x=dict(zip(copies,w))
            z=relever(k,copies,x)
            assert all(evaluer(c,x) for c in F)==all(evaluer(c,z) for c in libres)
    print('20 signatures vérifiées par portées et mots des variables sources.')
    # Pour les deux exemples suivants, parcourir même les lignes de remplissage.
    for F in [[(1,2,-3)]*3,list(product((1,-1),(2,-2),(3,-3)))]:
        k,M,copies=codage(F)
        taille=(1<<k)-1
        verifs=0
        for word in product((0,1),repeat=3):
            x=[0,*word]
            z=relever(k,copies,x)
            vrai=all(evaluer(t,x) for t in F)
            if vrai:
                nb=0
                for c in generer(k,M):
                    assert evaluer(c,z)
                    nb+=1
                assert nb==taille*(taille-1)//6
                verifs+=1
            else:
                assert any(not evaluer(c,z) for c in M.values())
        print('Entrée',len(F),'clauses. Points',taille,'lignes',taille*(taille-1)//6,
              'spéciales',len(M),'mots vérifiés',verifs)
        assert verifs==(7 if len(F)==3 else 0)

if __name__=='__main__':verifier()
