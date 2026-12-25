"""Une famille d'entrées linéaires denses pour le programme combiné, avec contrôle indépendant."""
from random import Random
from itertools import combinations
from correlations_par_alternance import combiner
from verifier_obstacle_paires import coder
from verifier_correlations_par_alternance import melanger

def geometrique(k,signes=False):
    """Chaque paire appartient exactement à la ligne {a,b,a XOR b}."""
    rng=Random(51963)
    return [tuple(i*(-1 if signes and rng.getrandbits(1) else 1) for i in (a,b,a^b))
            for a,b in combinations(range(1,2**k),2) if a^b>b]

def compiler_direct(C):
    n=max(abs(a) for c in C for a in c)
    r=n+1
    T=[]
    for j,(a,b,c) in enumerate(C):
        z=n+2+j
        T.extend([(a,b,z),(-z,c,r)])
    N=n+1+len(C)
    return N+len(T),coder([[(abs(i)-1,1 if i>0 else -1) for i in row] for row in T],N)

def controle(cnf):
    """Contrôle exponentiel par disjonction exhaustive, arrêt anticipé sur une clause vide."""
    visites=0
    def aux(F):
        nonlocal visites
        visites+=1
        while F:
            c=min(F,key=len)
            if not c:return False
            v=c[0]
            def branche(a):
                return [tuple(y for y in row if y!=-a) for row in F if a not in row]
            if len(c)==1:
                F=branche(v)
            else:
                return aux(branche(v)) or aux(branche(-v))
        return True
    return aux(cnf),visites

def tester():
    for sig in (False,True):
        T=geometrique(6,sig)
        assert len(T)==651
        n,B=compiler_direct(T)
        v,x,st=combiner(n,melanger(n,B,Random(31)))
        info=st.pop('affine')
        print('signes',sig,n,len(B),v,st,info,flush=True)
        if not sig:
            assert all(all(i>0 for i in row) for row in T)
        else:
            y,j=controle(T)
            print('Contrôle indépendant',y,j)
            assert not y
        assert v=='INCONNU' and st['unions']==0 and info['rang_vu']==63
    # Plusieurs ordres internes et plusieurs orientations des lignes.
    r=Random(613)
    for k in (4,5):
        for _ in range(10):
            T=geometrique(k,True)
            T=[r.sample(row,3) for row in T]
            n,B=compiler_direct(T)
            v,x,st=combiner(n,melanger(n,B,r))
            info=st['affine']
            assert v=='INCONNU' and st['unions']==0 and info['rang_vu']==(1<<k)-1
    print('20 autres permutations des portées, rangs 15 et 31, aucune union.')

if __name__=='__main__':tester()
