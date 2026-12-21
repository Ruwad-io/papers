#!/usr/bin/env python3
# Small-case tests: circuits with nested negations along a line (degrees and breakpoints, exact arithmetic).
# Notebook export, run top to bottom in one interpreter. Comments inside are in French.

# ── cell 1 · run_khwretsyj6hmhggzkdqkna76g3 · succeeded ─────────────────────────────────────────────

import json, itertools, random
from fractions import Fraction as F

# Circuit C_k sur k+1 variables : g0 = w1 ; g_i = w_{i+1} - max(g_{i-1} - w_{i+1}, w_{i+1} - g_{i-1})
# Portes : ('in',j) ('neg',a) ('add',a,b) ('max',[...])
def build(k):
    G=[]; 
    def add(g): G.append(g); return len(G)-1
    w=[add(('in',j)) for j in range(k+1)]
    g=w[0]
    for i in range(1,k+1):
        c=w[i]
        nc=add(('neg',c)); ng=add(('neg',g))
        a=add(('add',g,nc)); b=add(('add',c,ng))
        m=add(('max',[a,b])); nm=add(('neg',m))
        g=add(('add',c,nm))
    return G,g

def stats(G):
    deg=[];nd=[]
    for x in G:
        if x[0]=='in': deg.append(1); nd.append(0)
        elif x[0]=='neg': deg.append(deg[x[1]]); nd.append(nd[x[1]]+1)
        elif x[0]=='add': deg.append(deg[x[1]]+deg[x[2]]); nd.append(max(nd[x[1]],nd[x[2]]))
        else: deg.append(max(deg[a] for a in x[1])); nd.append(max(nd[a] for a in x[1]))
    return max(deg),max(nd)

def ev(G,out,w):
    v=[]
    for x in G:
        if x[0]=='in': v.append(w[x[1]])
        elif x[0]=='neg': v.append(-v[x[1]])
        elif x[0]=='add': v.append(v[x[1]]+v[x[2]])
        else: v.append(max(v[a] for a in x[1]))
    return v[out]

def breakpoints(G,out,k):
    # le long de w1=t, w_{i+1}=2^{k-i}; fonction affine par morceaux à cassures entières (demi-entières au plus) : on échantillonne au pas 1/2
    cst=[2**(k-i) for i in range(1,k+1)]
    ts=[F(j,2) for j in range(-4, 2*(2**k)+5)]
    vals=[ev(G,out,[t]+cst) for t in ts]
    slopes=[(vals[j+1]-vals[j])/(ts[j+1]-ts[j]) for j in range(len(ts)-1)]
    nb=sum(1 for j in range(len(slopes)-1) if slopes[j]!=slopes[j+1])
    return nb, sorted(set(slopes)), max(abs(s) for s in slopes)

# Forme différence naïve porte par porte, tropicaux symboliques : ensembles d'exposants (coefficients 0)
def dc(G,out,n):
    P=[]
    def mink(X,Y): return frozenset(tuple(a+b for a,b in zip(x,y)) for x in X for y in Y)
    zero=frozenset([tuple([0]*n)])
    for x in G:
        if x[0]=='in':
            e=[0]*n; e[x[1]]=1; P.append((frozenset([tuple(e)]),zero))
        elif x[0]=='neg': A,B=P[x[1]]; P.append((B,A))
        elif x[0]=='add':
            A1,B1=P[x[1]];A2,B2=P[x[2]]; P.append((mink(A1,A2),mink(B1,B2)))
        else:
            (A1,B1),(A2,B2)=[P[a] for a in x[1]]
            P.append((mink(A1,B2)|mink(A2,B1), mink(B1,B2)))
    return P[out]

res=[]
for k in range(1,9):
    G,out=build(k); D,d=stats(G)
    nb,sl,ms=breakpoints(G,out,k)
    row=dict(k=k,taille=len(G),Delta=D,nd=d,cassures=nb,attendu=2**k-1,pentes=[str(s) for s in sl])
    if k<=4:
        A,B=dc(G,out,k+1)
        row['degB_w1']=max(e[0] for e in B); row['degA_w1']=max(e[0] for e in A)
        row['degB']=max(sum(e) for e in B)
        # contrôle A-B = g aux points aléatoires
        ok=True
        for _ in range(200):
            w=[random.randint(-50,50) for _ in range(k+1)]
            a=max(sum(ei*wi for ei,wi in zip(e,w)) for e in A); b=max(sum(ei*wi for ei,wi in zip(e,w)) for e in B)
            ok &= (a-b==ev(G,out,w))
        row['AmoinsB_ok']=ok
    res.append(row); print(row)
json.dump(res,open('verif_1d_scie_sortie.json','w'),indent=1,ensure_ascii=False)

