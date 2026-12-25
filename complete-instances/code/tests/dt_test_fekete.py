# Run with the Claude Science compute tool (fresh Python kernel); output in the OUTPUT-*.txt file of the same name.
import math, itertools, random
import numpy as np
out=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s)
# --- Theorem U constants
c=18**(1/3)*math.sqrt(18000); P("U1 18^(1/3)*sqrt(18000) =",c)
c2=c*4**(1/3); P("U1 times 4^(1/3) =",c2, " 504*that =",504*c2)
assert 504*c2<281306
P("U1 sqrt(18000)/6 =",math.sqrt(18000)/6, " c2*2^(-2/3)=",c2*2**(-2/3))
# check case j<=0 inequality for all k: 351.6*2^k > 22.37*3^(k/2) <=> ratio (2/sqrt3)^k * 351.6/22.37 >1, increasing
assert c2*2**(-2/3) > 22.37
def tau(k):
    N=3**k; L=N.bit_length()-1   # floor(log2 N)
    assert 2**L<=N<2**(L+1)
    return math.comb(L+2,3)
best=(0,0)
for k in range(1,5001):
    t=tau(k); lnN=k*math.log(3)
    q=(3+4*t*lnN*(1+281306*t*t))/k**10
    if k>=3 and q>best[0]: best=(q,k)
P("U2 max over 3<=k<=5000 of (3+4 tau lnN (1+281306 tau^2))/k^10 =",best)
a=math.log2(3)
def ub(k):
    t=(k*a+2)**3/6; return (3+4*t*k*math.log(3)*(1+281306*t*t))/k**10
P("U2 upper bound function at k=5000:",ub(5000)," k=10^6:",ub(10**6))
# monotonic decreasing check of ub on a grid
vals=[ub(k) for k in range(5000,200000,997)]; assert all(x>y for x,y in zip(vals,vals[1:]))
# --- Cor 2 with Tyrrell gamma>=2.218
P("C2 2.218^3 =",2.218**3," 2.218^4 =",2.218**4," 2.218^5=",2.218**5)
# --- doubling constants
for al in [0.0,0.25,0.5,0.9]:
    n=7
    rho=(lambda m:1+math.log(m)) if al==0 else (lambda m:m**al)
    S=sum(rho(2**i*n)/2**i for i in range(1,200))
    K=(1+2*math.log(2)) if al==0 else 2**(al-1)/(1-2**(al-1))
    P("L3 alpha",al,"sum",S,"K*rho(n)",K*rho(n)); assert S<=K*rho(n)+1e-9
S=sum(s/2**(s+1) for s in range(0,200)); P("G sum s/2^(s+1) =",S)
# --- Theorem F constants
R0=200**67; R=R0+11456
P("F log2 R0 =",math.log2(R0)," 6 log2 R =",6*math.log2(R))
b=math.log2(3)-2/3
P("F B_655 log2 =",b*655-math.log2(655)/6)
# --- epsilon_0/144 lower bound constant for Cor S
eps0=380**-4; P("S eps0/144 =",eps0/144)
# --- unsat instance on AG(3,3)
pts=list(itertools.product(range(3),repeat=3)); idx={p:i for i,p in enumerate(pts)}
lines=set()
for x in pts:
    for v in pts:
        if v==(0,0,0): continue
        l=frozenset(idx[tuple((x[i]+t*v[i])%3 for i in range(3))] for t in range(3)); lines.add(l)
lines=[sorted(l) for l in lines]; P("AG(3,3): points",len(pts),"lines",len(lines))
def dpll(clauses,assign):
    # clauses: list of list of literals (var+1 or -(var+1))
    while True:
        unit=None; new=[]
        for cl in clauses:
            if any((l>0 and assign.get(abs(l)-1)==1) or (l<0 and assign.get(abs(l)-1)==0) for l in cl): continue
            rest=[l for l in cl if abs(l)-1 not in assign]
            if not rest: return False
            if len(rest)==1: unit=rest[0]
            new.append(rest)
        clauses=new
        if not clauses: return True
        if unit is None: break
        assign[abs(unit)-1]=1 if unit>0 else 0
    v=abs(clauses[0][0])-1
    for val in (0,1):
        a=dict(assign); a[v]=val
        if dpll(clauses,a): return True
    return False
rng=random.Random(1)
found=None
for trial in range(2000):
    signs=[[rng.choice((1,-1)) for _ in range(3)] for _ in lines]
    cls=[[s*(v+1) for s,v in zip(sg,l)] for sg,l in zip(signs,lines)]
    if not dpll(cls,{}):
        found=cls; P("unsat signing found at trial",trial); break
# independent exhaustive check: 2^12 outer x 2^15 inner, bit-packed
cls=found
inner=np.arange(2**15,dtype=np.uint32)
bits={v:((inner>>(v-12))&1).astype(bool) for v in range(12,27)}
sat_count=0
for outer in range(2**12):
    ok=np.ones(2**15,dtype=bool)
    for cl in cls:
        sat=np.zeros(2**15,dtype=bool); done=False
        for l in cl:
            v=abs(l)-1; want=1 if l>0 else 0
            if v<12:
                if ((outer>>v)&1)==want: done=True; break
            else:
                sat|= bits[v] if want==1 else ~bits[v]
        if not done: ok&=sat
        if not ok.any(): break
    sat_count+=int(ok.sum())
P("exhaustive count of models of the signing:",sat_count)
P("signing (lines with signs):", [(l, [1 if x>0 else 0 for x in cl]) for l,cl in zip(lines,cls)][:3],"...")
import json
open('U_constants_output.txt','w').write("\n".join(out))
json.dump({"points":pts,"clauses":cls},open('AG33_unsat_instance.json','w'))
