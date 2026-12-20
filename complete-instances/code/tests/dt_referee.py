# Run with the Claude Science compute tool (fresh Python kernel); output in the OUTPUT-*.txt file of the same name.
import itertools, math, random
from math import comb
out=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s)
rng=random.Random(7)
def g(n,y): return comb(y,3)+(n-y)*comb(y-1,2)
def solutions(n,cons):
    sols=[]
    for x in range(2**n):
        ok=True
        for t,s in cons.items():
            w=tuple((x>>i)&1 for i in t)
            if w==s or w==tuple(1-v for v in s): ok=False;break
        if ok: sols.append(x)
    return sols
def shattered(n,sols,Y):
    pats=set(tuple((x>>i)&1 for i in Y) for x in sols); return len(pats)==2**len(Y)
# R1: random instances, check star lemma + (a) lower bound + heavy-pair identity
viol=0; checked=0
for trial in range(1500):
    n=rng.choice([5,6,7])
    triples=list(itertools.combinations(range(n),3))
    pmiss=rng.choice([0.3,0.6,0.85,0.95])
    cons={t:tuple(rng.randint(0,1) for _ in range(3)) for t in triples if rng.random()>pmiss}
    q=len(triples)-len(cons)
    sols=solutions(n,cons)
    if not sols: continue
    for y in range(3,n+1):
        for Y in itertools.combinations(range(n),y):
            if not shattered(n,sols,Y): continue
            checked+=1
            if any(t in cons for t in itertools.combinations(Y,3)): viol+=1
            for c in range(n):
                if c in Y: continue
                Pc=[e for e in itertools.combinations(Y,2) if tuple(sorted(e+(c,))) in cons]
                for e,f in itertools.combinations(Pc,2):
                    if not set(e)&set(f): viol+=1
                if len(Pc)>max(y-1,3): viol+=1
            if y>=4 and q<g(n,y): viol+=1
P("R1 shattered sets checked",checked,"violations",viol)
# R2: construction of (a): exactly g_n(y) missing and B shattered, n<=9
bad=0
for n in range(4,10):
    for y in range(4,n+1):
        B=list(range(y)); b0=0; D=list(range(y,n)); cons={}
        for t in itertools.combinations(range(n),3):
            tD=[v for v in t if v in D]
            if len(tD)>=2:
                d1,d2=tD[0],tD[1]; cons[t]=tuple(0 if v==d1 else 1 if v==d2 else 0 for v in t)
            elif len(tD)==1 and b0 in t:
                cons[t]=tuple(1 if v==b0 else 0 for v in t)
        q=comb(n,3)-len(cons)
        if q!=g(n,y): bad+=1
        if n<=8:
            sols=solutions(n,cons)
            if not shattered(n,sols,B): bad+=1
P("R2 construction failures",bad)
# R3: lem:kk on random graphs/3-graphs: #cliques of size y <= C(x,y)
def binr(x,j):
    r=1.0
    for i in range(j): r*= (x-i)
    return r/math.factorial(j)
def solvex(e,k):
    lo,hi=k,1e6
    for _ in range(200):
        mid=(lo+hi)/2
        if binr(mid,k)<e: lo=mid
        else: hi=mid
    return hi
bad=0
for trial in range(400):
    k=rng.choice([2,3]); nu=rng.randint(5,9)
    allk=list(itertools.combinations(range(nu),k)); p=rng.random()
    M=set(t for t in allk if rng.random()<p)
    if not M: continue
    x=solvex(len(M),k)
    for y in range(k,nu+1):
        cnt=sum(1 for Y in itertools.combinations(range(nu),y) if all(t in M for t in itertools.combinations(Y,k)))
        if cnt>binr(x,y)+1e-6: bad+=1
    tot=sum(1 for y in range(0,nu+1) for Y in itertools.combinations(range(nu),y) if all(t in M for t in itertools.combinations(Y,k)))
    if tot> sum(comb(nu,i) for i in range(k))+2**math.ceil(x-1e-9): bad+=1
P("R3 lem:kk violations",bad)
# R4: greedy order of thm:naesharp(c): q_r <= q r(r-1)(r-2)/(n(n-1)(n-2))
bad=0
for trial in range(300):
    n=rng.randint(6,14); triples=list(itertools.combinations(range(n),3))
    Mset=set(t for t in triples if rng.random()<rng.random())
    q=len(Mset); R=set(range(n)); qr={n:q}
    for r in range(n,3,-1):
        deg={v:sum(1 for t in Mset if v in t and set(t)<=R) for v in R}
        v=max(R,key=lambda u:deg[u]); R.remove(v)
        qr[r-1]=sum(1 for t in Mset if set(t)<=R)
    for r,val in qr.items():
        if val> q*r*(r-1)*(r-2)/(n*(n-1)*(n-2))+1e-9: bad+=1
P("R4 greedy-order violations",bad)
# R5: lem:heavy numeric inequalities on grid
bad=0
for d in [0.01,0.05,0.1,0.2,0.25]:
    for n in [math.ceil(5/d), 2*math.ceil(5/d), 1000]:
        if n<5/d: continue
        if (1-d)*n-2<0.65*n-1e-9: bad+=1
        if 2>0.4*d*n+1e-9: bad+=1
        if 3/(0.65*n)*(d*n*n/4)>1.16*d*n: bad+=1
        if (n/2-1)*(n/2-2)<0.18*n*n-1e-9 or 0.18*n*n<=0.75*n: bad+=1
    if (1+2*d)**2*(1-2*d)<1: bad+=1
    if 1-d-0.4*d-0.58*d<1-2*d: bad+=1
P("R5 numeric inequalities of lem:heavy violations",bad)
P("R5b 1/(1-2d) vs 1+2d at d=0.25:",1/(1-0.5),1.5," (overview claim h<=(1+2d)q/n is not what lem:heavy(i) gives)")
# R6: rem:quant: smallest k from which eps0/(576(d+1)) 2^{bd-sqrt(16d/3)} >= 2^{bk-3 sqrt k}, d=k-6
b=math.log2(3)-2/3; eps0=380**-4
def lhs(k):
    d=k-6; return math.log2(eps0/(576*(d+1)))+b*d-math.sqrt(16*d/3)
def rhs(k): return b*k-3*math.sqrt(k)
first=None; last_fail=None
for k in range(20,200000):
    if lhs(k)<rhs(k): last_fail=k
P("R6 last k where rem:quant final inequality fails:",last_fail)
# H estimate: dH(j/d) >= bd-2 for d>=12, j=floor(d/3)
def H(x): return -x*math.log2(x)-(1-x)*math.log2(1-x)
bad=sum(1 for d in range(12,5000) if d*H((d//3)/d)<b*d-2)
P("R6b dH(j/d)>=bd-2 failures for 12<=d<5000:",bad)
open('referee_checks_output.txt','w').write("\n".join(out))


# --- re-check of lem:kk failures (all with y > x and negative generalized binomial)
import itertools, math, random
from math import comb
rng=random.Random(7)
def binr(x,j):
    r=1.0
    for i in range(j): r*= (x-i)
    return r/math.factorial(j)
def solvex(e,k):
    lo,hi=k,1e6
    for _ in range(200):
        mid=(lo+hi)/2
        if binr(mid,k)<e: lo=mid
        else: hi=mid
    return hi
in_range=0; above=0; above_neg=0; above_nonzero_count=0; tot_bad=0; example=None
for trial in range(2000):
    k=rng.choice([2,3]); nu=rng.randint(5,9)
    allk=list(itertools.combinations(range(nu),k)); p=rng.random()
    M=set(t for t in allk if rng.random()<p)
    if not M: continue
    x=solvex(len(M),k)
    for y in range(k,nu+1):
        cnt=sum(1 for Y in itertools.combinations(range(nu),y) if all(t in M for t in itertools.combinations(Y,k)))
        if cnt>binr(x,y)+1e-6:
            if y<=x+1e-9: in_range+=1
            else:
                above+=1
                if cnt>0: above_nonzero_count+=1
                if binr(x,y)<0: above_neg+=1
                if example is None: example=(k,len(M),x,y,cnt,binr(x,y))
    totc=sum(1 for y in range(0,nu+1) for Y in itertools.combinations(range(nu),y) if all(t in M for t in itertools.combinations(Y,k)))
    if totc> sum(comb(nu,i) for i in range(k))+2**math.ceil(x-1e-9): tot_bad+=1
s=f"violations with y<=x: {in_range}; with y>x: {above} (of which count>0: {above_nonzero_count}, C(x,y)<0: {above_neg}); total-count bound violations: {tot_bad}; example (k,e,x,y,count,C(x,y)) = {example}"
print(s); open('referee_kk_recheck.txt','w').write(s)
