# Independent check of the three-state gadget, tropical and dyadic versions. Fixed seed, about 25 seconds.
import itertools,random
from fractions import Fraction as F
SH={('+','+'):[(1,2)],('-','-'):[(2,1)],('+','-'):[(2,3),(3,2)],('-','+'):[(1,3),(3,1)]}
BC={(1,1,1,2):(0,2),(-1,-1,2,1):(2,0),(1,-1,2,3):(1,0),(1,-1,3,2):(0,1),(-1,1,1,3):(1,2),(-1,1,3,1):(2,1)}
T=lambda c,s:2 if s==c else -1
v=(-4,-1,5)
for (e,h,p,q),(b,c) in BC.items(): assert all(v[s]==h*q*T(c,s)-e*p*T(b,s) for s in range(3)) and b!=c
def mk(g,sgn,ins,Z,start,F_):
    D=2*g; c=lambda P:2*P+1
    code=lambda P,x:sgn[P]*D*x+c(P)
    iota=[code(start,Z)*T(2,s) for s in range(3)]; tau=[-code(F_,2)*T(2,s) for s in range(3)]
    L={'U':[[D*v[s] if s==t else None for t in range(3)] for s in range(3)]}
    K={'U':[[F(s==t) for t in range(3)] for s in range(3)]}
    for i,(P,a,p,b,q,Q) in enumerate(ins):
        B,C=BC[(sgn[P],sgn[Q],p,q)]
        for A in range(3):
            M=[[None]*3 for _ in range(3)];k=[[F(0)]*3 for _ in range(3)]
            for s in range(3):
                for t in range(3):
                    if (s==A)==(t==B):
                        M[s][t]=code(Q,b)*T(C,t)-code(P,a)*T(A,s); k[s][t]=F(1) if s==A else F(1,2)
            L[(i,A)]=M;K[(i,A)]=k
    return iota,tau,L,K,code
def step(x,M): return [max(x[s]+M[s][t] for s in range(3) if M[s][t] is not None) for t in range(3)]
def S(w,I): 
    x=I[0]
    for l in w:x=step(x,I[2][l])
    return max(x[s]+I[1][s] for s in range(3))
def val(w,I):
    iota,tau,L,K,_=I; m=[F(16)**y for y in iota]
    for l in w: m=[sum(m[s]*K[l][s][t]*(F(16)**L[l][s][t] if L[l][s][t] is not None else 0) for s in range(3)) for t in range(3)]
    q=[F(1,2),F(1,4),F(1,4)]
    return sum(m[s]*q[s]*F(16)**tau[s] for s in range(3))
def valid(w,ins,Z,start,F_):
    # direct semantic decoding, independent of the weights
    if w and w[0]=='U': return False
    P,x,A=start,Z,2;i=0
    while i<len(w):
        j,a=w[i];i+=1;u=0
        while i<len(w) and w[i]=='U':u+=1;i+=1
        P0,aa,p,bb,q,Q=ins[j]
        if P!=P0 or x!=aa+p*u or a!=A:return False
        x=bb+q*u;P=Q;A=BC[(sg[P0],sg[Q],p,q)][1]
    return P==F_ and x==2 and A==2
random.seed(1);tot=nv=nr=0;mins=None
for trial in range(1000):
    g=random.randint(2,4);sg=[random.choice([1,-1]) for _ in range(g)];sg[0]=1;sg[-1]=1
    ins=[]
    for _ in range(random.randint(2,4)):
        P=random.randrange(g-1);Q=random.randrange(g)
        p,q=random.choice(SH[('+' if sg[P]>0 else '-','+' if sg[Q]>0 else '-')])
        if Q==g-1:
            if sg[P]!=1: continue
            p,q=1,2
        ins.append((P,random.randint(1,3),p,random.randint(1,3),q,Q))
    if not ins: continue
    Z=random.randint(1,4);I=mk(g,sg,ins,Z,0,g-1)
    al=list(I[2]);W=[w for n in range(4) for w in itertools.product(al,repeat=n)]
    W+= [tuple(random.choice(al) for _ in range(random.randint(4,9))) for _ in range(60)]
    # guided words: legal runs, to reach valid ones and near misses
    for _ in range(60):
        P,x,A,w=0,Z,2,[]
        for _ in range(4):
            c=[(j,t) for j,t in enumerate(ins) if t[0]==P and x>=t[1] and (x-t[1])%t[2]==0]
            if not c or x>40: break
            j,t=random.choice(c);u=(x-t[1])//t[2];w+=[(j,A)]+['U']*u;A=BC[(sg[P],sg[t[5]],t[2],t[4])][1];x=t[3]+t[4]*u;P=t[5]
            W.append(tuple(w))
            if w and random.random()<.3:
                z=list(w);z[random.randrange(len(z))]=random.choice(al);W.append(tuple(z))
    for n,w in enumerate(dict.fromkeys(W)):
        s=S(w,I);ok=valid(w,ins,Z,0,g-1);assert s>=0 and (s==0)==ok,(w,s,ok);tot+=1;nv+=ok
        if n%25==0 or ok:
            z=val(w,I);assert (z==1 if ok else z>=4),(w,z)
    # reset words: closed-path formula, lower bound, powers of a valid word, trace formula
    iota,tau,Lm,K,_=I
    R=[[tau[a]+iota[b]-1 for b in range(3)] for a in range(3)]
    th=[F(1,2),F(1,4),F(1,4)]
    RW=[[F(1,2)*th[a]*F(16)**tau[a]*F(16)**iota[b] for b in range(3)] for a in range(3)]
    TM={**Lm,'#':R};WM={l:[[K[l][a][b]*F(16)**Lm[l][a][b] if Lm[l][a][b] is not None else F(0) for b in range(3)] for a in range(3)] for l in Lm};WM['#']=RW
    def tm(w):
        M=[[0 if a==b else None for b in range(3)] for a in range(3)]
        for l in w: M=[[max((M[a][c]+TM[l][c][b] for c in range(3) if M[a][c] is not None and TM[l][c][b] is not None),default=None) for b in range(3)] for a in range(3)]
        return M
    good=[w for w in dict.fromkeys(W) if valid(w,ins,Z,0,g-1)];pool=list(dict.fromkeys(W))
    for _ in range(12):
        bl=[random.choice(good) if good and random.random()<.6 else random.choice(pool) for _ in range(random.randint(1,4))]
        w=[l for b in bl for l in ('#',)+tuple(b)];c=random.randrange(len(w));w=w[c:]+w[:c]
        M=tm(w);diag=max(x for x in (M[a][a] for a in range(3)) if x is not None)
        assert diag==sum(S(b,I)-1 for b in bl)
        k=sum(b in good for b in bl);assert max(x for r in M for x in r if x is not None)>=-k
        P=[[F(a==b) for b in range(3)] for a in range(3)]
        for l in w:P=[[sum(P[a][c]*WM[l][c][b] for c in range(3)) for b in range(3)] for a in range(3)]
        tr=F(1)
        for b in bl:tr*=val(b,I)/2
        assert sum(P[a][a] for a in range(3))==tr;nr+=1
    for v0 in good[:1]:
        z=[max(x for r in tm((('#',)+tuple(v0))*j) for x in r if x is not None) for j in (1,2,3)]
        assert z[0]-z[1]==1==z[1]-z[2]
print('reset words',nr);print('words',tot,'valid',nv,'OK')
