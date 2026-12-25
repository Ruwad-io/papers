"""Random one-head systems: exact decision against exhaustive search.
Unknown n in N^m, inequalities  sum_i r_i e^{s_i} n_i + r_0 e^{s_0} > 0."""
import random, sys, itertools, math
from fractions import Fraction
from onehead import Field, decide
seed=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(seed)
stat={}
bad=0
for it in range(N):
    D=random.choice([1,2]); F=Field(D); m=random.choice([2,2,3])
    s=[Fraction(random.randint(0,2),D) if random.random()<.7 else Fraction(0) for _ in range(m+1)]
    J=random.choice([1,2,2,3])
    R=[[random.randint(-4,4) for _ in range(m+1)] for _ in range(J)]
    kind=random.random()
    if kind<.55:   # narrow strip  0 < l(n) < width : the hard case
        R=[R[0],[-x for x in R[0]]]; R[1][m]+=random.randint(1,2)
    A=[[F.exp(s[i],r[i]) for i in range(m)] for r in R]; b=[-F.exp(s[m],r[m]) for r in R]
    A+=[[F(int(i==j)) for i in range(m)] for j in range(m)]; b+=[F(-1)]*m
    ans,info=decide(F,A,b)
    w=[math.exp(x) for x in s]; B=60 if m==2 else 22
    found=None
    for n in itertools.product(range(B),repeat=m):
        vals=[sum(r[i]*w[i]*n[i] for i in range(m))+r[m]*w[m] for r in R]
        if all(v>1e-9 for v in vals): found=n;break
    key=(ans, 'witness' if found else 'none in box', 'quotient' if info.get('U') else 'direct')
    stat[key]=stat.get(key,0)+1
    if ans=='empty' and found: bad+=1; print('MISMATCH',R,s,found)
    if ans=='nonempty' and not found:
        # wider search, two letters only
        if m==2:
            for n in itertools.product(range(700),repeat=2):
                if all(sum(r[i]*w[i]*n[i] for i in range(2))+r[2]*w[2]>1e-9 for r in R): found=n;break
        print('far witness',R,[str(x) for x in s],found)
print(seed,'mismatches',bad); [print(k,v) for k,v in sorted(stat.items())]
