"""Projection sûre de deux équations sur un bit, puis essais d'un seul bit.
Un choix arbitraire ne sert qu'à proposer un témoin, jamais à réfuter.
"""
from itertools import combinations_with_replacement
from verifier_totaux_et_couplage import correct

def supports(ligne,autre,fixe):
    """Supports exacts par deux sommes entières. Même un très grand module ne grossit pas la table."""
    p,a,b=ligne
    q,c,d=autre
    indices=sorted(a.keys()|c.keys())
    etapes=[]
    S={(0,0)}
    for i in indices:
        u,v=a.get(i,0),c.get(i,0)
        vals=(fixe[i],) if i in fixe else (0,1)
        etapes.append((S,i,u,v,vals))
        S={(x+u*t,y+v*t) for x,y in S for t in vals}
    S={(x,y) for x,y in S if (x-b)%p==0 and (y-d)%q==0}
    if not S:return None
    forces={}
    for avant,i,u,v,vals in reversed(etapes):
        prev=set()
        permis=set()
        for t in vals:
            bons={(x,y) for x,y in avant if (x+u*t,y+v*t) in S}
            if bons:
                prev.update(bons)
                permis.add(t)
        if len(permis)==1:forces[i]=permis.pop()
        S=prev
    return forces

def propager(paires,fixe):
    fixe=fixe.copy()
    while True:
        nb=len(fixe)
        for a,b in paires:
            plus=supports(a,b,fixe)
            if plus is None:return None
            fixe.update(plus)
        if len(fixe)==nb:return fixe

def preparer(B):
    return list(combinations_with_replacement([(p,dict(a),b) for p,a,b in B],2))

def filtrer(n,paires):
    """Pas de branchement récursif. Rejeter une valeur si sa propagation échoue."""
    f=propager(paires,{})
    while f is not None:
        for i in range(n):
            if i in f:continue
            g=propager(paires,{**f,i:0})
            h=propager(paires,{**f,i:1})
            if g is None or h is None:
                f=h if g is None else g
                break
            commun={k:v for k,v in g.items() if h.get(k)==v and k not in f}
            if commun:
                f=propager(paires,{**f,**commun})
                break
        else:return f
    return None

def projeter(n,B):
    paires=preparer(B)
    f=filtrer(n,paires)
    if f is None:return 'NON',None,'paires'
    # Les choix ci-dessous servent exclusivement à proposer un témoin.
    essai=len(f)!=n
    for i in range(n):
        if i not in f:
            g=propager(paires,{**f,i:0})
            if g is None:g=propager(paires,{**f,i:1})
            if g is None:return 'INCONNU',None,'abstention'
            f=g
    x=[f[i] for i in range(n)]
    assert correct(x,B)
    return 'OUI',x,'témoin' if essai else 'paires'

def fano():
    return [(5,[((i+j)%7,1) for j in (0,1,3)]+[(7+i,-1)],1) for i in range(7)]

if __name__=='__main__':
    from itertools import product
    from random import Random
    rng=Random(9782)
    for _ in range(240):
        n=rng.randrange(3,10)
        pair=[(rng.choice([3,5,7,9]),[(i,rng.choice([1,-1])) for i in
               rng.sample(range(n),rng.randrange(1,n+1))],rng.randrange(-5,6)) for j in range(2)]
        fixe={i:rng.randrange(2) for i in range(n) if rng.random()<.25}
        mots=[x for x in product((0,1),repeat=n) if correct(x,pair) and all(x[i]==v for i,v in fixe.items())]
        a,b=[(p,dict(row),c) for p,row,c in pair]
        idx=a[1].keys()|b[1].keys()
        assert supports(a,b,fixe)==(None if not mots else {
            i:mots[0][i] for i in idx if all(x[i]==mots[0][i] for x in mots)})
    B=fano()
    assert filtrer(14,preparer(B))=={}
    assert all(propager(preparer(B),{i:t})=={i:t} for i in range(14) for t in range(2))
    assert not any(correct(x,B) for x in product((0,1),repeat=14))
    assert projeter(14,B)[0]=='INCONNU'
    print('240 paires conformes. Fano impossible, 28 choix unitaires sans déduction, abstention.')
