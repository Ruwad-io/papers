"""Section 57. Un nombre linéaire de paires à distinguer dans un réseau régulier.
Les quatre colonnes du gadget EQ suivent Darmann, Döcker et Dorn, lemme 3.2.
"""
from collections import Counter
from itertools import combinations, product
import networkx as nx
from verifier_onde_et_flot_signe import (
    verifier, cout, graphe, impulsion, diffuser, basculer, rang_mod,
)

EQ="ah2 bd4 cei fg1 ag4 be3 di1 cfh af3 bi2 eh1 cdg abc def ghi".split()
NOMS="1234abcdefghi"
PARALLELES=[[(i,4+(a^j),8+(i^a^j)) for i,a in enumerate((0,2,3,1))] for j in range(4)]


def eq_verifie():
    possibles=Counter()
    for x in product((1,-1),repeat=13):
        m=dict(zip(NOMS,x))
        if all(len({m[i] for i in t})==2 for t in EQ):
            possibles[x[:4]]+=1
    assert set(possibles)=={(1,)*4,(-1,)*4}
    print('EQ, prolongements par mot des quatre ports',possibles)


TORSIONS=[
    ['001 010 010 001','000 000 010 001'],
    ['001 000 001 010','000 010 010 001'],
    ['000 010 010 000','001 000 000 010'],
]


def lignes(index):
    return ((2,3) if index==0 else (1,2))


def plan(index,numero):
    f=PARALLELES[lignes(index)[numero]]
    for t,masque in zip(f,TORSIONS[index][numero].split()):
        yield [(j,int(bit)) for j,bit in zip(t,masque)]


def rang():
    from sympy import Matrix
    e=Matrix([[int(i in cl) for i in NOMS] for cl in EQ])
    assert e.rank()==13
    a=[[int(i%12==j) for i in range(36)] for j in range(12)]
    for index in range(3):
        for numero in (0,1):
            for t in plan(index,numero):
                l=[0]*36
                for j,bit in t: l[12*index+j]=(-1)**bit
                a.append(l)
    assert abs(Matrix(a).det())==512
    print('EQ de rang 13 et déterminant interne de valeur absolue 512')


def instance(k):
    assert k>=1
    depart=[]
    solution=[]
    col=[[] for _ in range(4)]
    def nouveau(x,y):
        depart.append(x)
        solution.append(y)
        return len(depart)-1
    def fil(n,s,t):
        table=[]
        for j in range(n):
            pos={}
            for a in NOMS:
                if a=='2' and j:
                    pos[a]=table[-1]['3']
                else:
                    signe=1 if a in '1234cdh' else -1
                    pos[a]=nouveau(s*signe,t*signe)
            couleurs=(0,2,1,3) if j%2==0 else (0,2,3,1)
            for ligne,cl in enumerate(EQ):
                col[couleurs[ligne//4]].append(tuple(pos[a] for a in cl))
            table.append(pos)
        return table
    bras=[fil(k+1,1,-1 if j==0 else 1) for j in range(3)]
    d=fil(3*k,-1,-1)
    col[3].append(tuple(ligne[k]['4'] for ligne in bras))
    permutations=[]
    for i,ligne in enumerate(bras):
        for j in range(k):
            a=ligne[j]['4']
            h=i*k+j
            b=d[h]['1']
            x,y,z=[tuple(nouveau(s,u) for u in us) for s,us in (
                (-1,(-1,1) if i==0 else (-1,-1)),
                (-1,(-1,1) if i==0 else (-1,-1)),
                (1,(1,-1) if i==0 else (1,1)))]
            col[1].append((a,*x))
            col[3].append((a,*y))
            col[3 if h%2==0 else 1].append((b,*z))
            col[0].extend(zip(x,y,z))
            permutations.append((x,y,z))
    n=len(depart)
    assert n==90*k+40 and sum(map(len,col))==105*k+46
    assert cout([a for f in col for a in f],depart)==1
    assert cout([a for f in col for a in f],solution)==0
    for f in col:
        assert len({i for a in f for i in a})==3*len(f)
    # Douze copies, complétion des couleurs manquantes par le carré latin du §54.
    classes=[]
    deplaces={i for p in permutations for a in p for i in a}
    for r,f in enumerate(col):
        classe=[tuple(12*i+l for i in t) for t in f for l in range(12)]
        manquants=set(range(n))-{i for a in f for i in a}
        classe.extend(tuple(12*i+l for l in t) for i in sorted(manquants-deplaces) for t in PARALLELES[r])
        for h,paires in enumerate(permutations):
            for index,paire in enumerate(paires):
                if paire[0] not in manquants: continue
                assert paire[1] in manquants
                nature=0 if index==0 or (index==2 and h%2==1) else 1
                numero=lignes(nature).index(r)
                for t in plan(index,numero):
                    for b in (0,1):
                        classe.append(tuple(12*paire[b^bit]+j for j,bit in t))
        assert sorted(i for a in classe for i in a)==list(range(12*n))
        classes.append(classe)
    def copier(x):
        return tuple(v*(1 if i<4 else -1) for v in x for i in range(12))
    s,t=copier(depart),copier(solution)
    involutions=[{12*i+l:12*j+l for a,b in p for i,j in [(a,b),(b,a)] for l in range(12)}
                 for p in permutations]
    return classes,s,t,involutions


def tester(k):
    classes,s,solution,inv=instance(k)
    a=[t for f in classes for t in f]
    verifier(a,s)
    assert cout(a,s)==12 and cout(a,solution)==0
    assert len(set().union(*inv))==72*len(inv)
    modifiees=0
    for p in inv:
        assert all(p[p[i]]==i and s[i]==s[j] for i,j in p.items())
        for f in classes:
            assert {frozenset(p.get(i,i) for i in t) for t in f}==set(map(frozenset,f))
        modifiees+=int(any(solution[i]!=solution[j] for i,j in p.items()))
    assert modifiees==k
    print('k',k,len(s),'bits',len(a),'triplets, involutions',len(inv),'brisées',modifiees)
    # Une source sur k-1 liaisons, poids distincts. Aucune baisse certifiée.
    u=impulsion(a,s)
    for i,p in enumerate(inv[:k-1]):
        u[min(p)]+=i+1
    c,d=graphe(a,s)
    for t in range(4):
        assert all(u[i]==u[j] for p in inv[k-1:] for i,j in p.items())
        b,x,g=basculer(c,d,u)
        assert b==g==0
        u=diffuser(a,s,u)


if __name__=='__main__':
    eq_verifie()
    rang()
    for k in (1,2,4): tester(k)
