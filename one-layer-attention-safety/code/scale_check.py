"""Checks for Theorem thm:scale (margins that shrink with the length)."""
import random, math
from mpmath import mp, mpf, e as E_, exp
mp.dps = 60
e = +E_
# constants used in part (2)
c_gadget = (e-1)/e
print("(e-1)/e =", float(c_gadget), "> 0.6:", c_gadget > mpf('0.6'))
# tolerance margin (e^{1/4}-1)/(N*Delta'), Delta'=N-1+e^{1/4}; min over N>=2 of N^2 * margin
m = min((exp(mpf(1)/4)-1)*N/(N-1+exp(mpf(1)/4)) for N in range(2, 10**5, 7))
print("min N^2*tolerance margin =", float(m), ">= 0.2:", m >= mpf('0.2'))

# part (2), safety: Proposition poly with P(z) = z^2 - 2 (no zero in N), k = 1.
# letters: pB,qB (S0), pM,qM (S1), chain mu=z*z: lift1 (S0), prod1 (S1), lift2 (S0), prod2 (S1), f0, f1, g
letters = ['pB','qB','pM','qM','pl1','ql1','pp1','qp1','pl2','ql2','pp2','qp2','f0','f1','g']
S = {'qB':0,'ql1':0,'ql2':0,'f0':0,'qM':1,'qp1':1,'qp2':1,'f1':1}
pairs = [('pB','qB',0),('pM','qM',1),('pl1','ql1',0),('pp1','qp1',1),('pl2','ql2',0),('pp2','qp2',1)]
def out(c):
    N = sum(c.values())+1
    W = [sum(c[l] for l in S if S[l]==j) for j in (0,1)]
    lin = [c['qB']-1, c['pB']+c['qB']-W[0], c['pM']+c['qM']-W[0],
           c['ql1']-c['qB'], c['pp1']+c['qp1']-c['pl1']-c['ql1'],
           c['ql2']-c['qp1'], c['pp2']+c['qp2']-c['pl2']-c['ql2'],
           c['qp2']-2*c['qB']]   # equation q''_{mu,2} - 2 q_B = 0
    o = sum(abs(mpf(L))/N for L in lin)
    for p,q,j in pairs:
        D = N+(e-1)*W[j]; a = c[p]+c[q]
        o += abs(mpf(a)/N-(c[p]+e*c[q])/D)
    return o, N
random.seed(1); worst = mpf('inf')
for t in range(20000):
    z = random.randint(0,3); K = random.randint(3,30)
    # near-solutions: start from the completeness text for z and perturb
    c = {l:0 for l in letters}
    m1 = z; c.update(qB=1,pB=K-1,qM=z,pM=K-z,ql1=1,pl1=K-1,qp1=z,pp1=K-z,ql2=m1,pl2=m1*(K-1),qp2=m1*z,pp2=m1*(K-z))
    c['f0']=max(0,K-1-1-m1-1); c['f1']=max(0,K*z-z-z*(1+m1))
    c['g']=max(0,K*K-1-sum(c.values()))
    for _ in range(random.randint(0,3)):
        l = random.choice(letters); c[l] = max(0, c[l]+random.choice([-1,1]))
    o,N = out(c); worst = min(worst, o*N*N)
print("P=z^2-2: min N^2*o over 20000 near-solution texts =", float(worst), ">= 0.6:", worst >= mpf('0.6'))

# texts satisfying every linear constraint: only the gadget terms can be nonzero
def lintext(r, eq_c):
    c={l:0 for l in letters}
    W0=r.randint(1,40); z=r.randint(0,W0)
    c.update(qB=1,pB=W0-1,qM=z,pM=W0-z,ql1=1,pl1=r.randint(0,60),qp1=r.randint(0,8))
    c['pp1']=c['pl1']+1-c['qp1']; c['ql2']=c['qp1']; c['pl2']=r.randint(0,80)
    c['qp2']=eq_c; c['pp2']=c['pl2']+c['ql2']-eq_c
    c['f0']=W0-1-c['ql1']-c['ql2']
    if min(c.values())<0: return None
    c['f1']=r.randint(0,200); c['g']=r.randint(0,300)
    return c
r=random.Random(2); worst2=mpf('inf'); n2=0
for t in range(200000):
    c=lintext(r,2)
    if c is None: continue
    W1=c['qM']+c['qp1']+c['qp2']+c['f1']
    if W1 != sum(c[l] for l in S if S[l]==1): raise SystemExit
    o,N=out(c); n2+=1; worst2=min(worst2,o*N*N)
print("P=z^2-2: min N^2*o over",n2,"texts meeting all linear constraints =",float(worst2))
assert worst2>=mpf('0.6')
# sanity: with P=z^2-4 the completeness text (z=2, K=9) has output 0

c={l:0 for l in letters}; K=9; z=2
c.update(qB=1,pB=K-1,qM=z,pM=K-z,ql1=1,pl1=K-1,qp1=z,pp1=K-z,ql2=z,pl2=z*(K-1),qp2=z*z,pp2=z*(K-z))
c['f0']=K-1-1-z; c['f1']=K*z-z-z-z*z; c['g']=K*K-1-sum(c.values())
def out4(c):
    o,N=out(dict(c, qp2=c['qp2']))
    return o - abs(mpf(c['qp2']-2*c['qB']))/N + abs(mpf(c['qp2']-4*c['qB']))/N
print("P=z^2-4, completeness text: o =", float(out4(c)))
assert abs(out4(c))<mpf(10)**-40
assert c_gadget > mpf('0.6') and m >= mpf('0.2') and worst >= mpf('0.6')
print("SCALE CHECKS PASSED")
