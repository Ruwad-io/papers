"""Vector majorant for the coefficients of H_j and QH_j (exact rationals).
z-part of Q: A z^3, B z^2 w, C z w^2, D w^3  (index shift s = +2,+1,0,-1 on the power of z)
w-part     : conj(A) w^3, conj(B) w^2 z, conj(C) w z^2, conj(D) z^3 (shift t = 0,+1,+2,+3)
nu_j(l) bounds the norm of the coefficient of z^l w^{j-l} in H_j; mu bounds QH_j."""
from fractions import Fraction as Fr
def majorants(jmax, nA, nB, nC, nD):
    q=[(2,nA),(1,nB),(0,nC),(-1,nD)]          # z-part: from l to l+s, factor l
    pw=[(0,nA),(1,nB),(2,nC),(3,nD)]          # w-part: from l to l+t, factor (j-l)
    nu={2:{1:Fr(1)}}; mu={}; M={2:Fr(1)}; MQ={}
    j=2
    while j<jmax:
        out={}
        for l,h in nu[j].items():
            for s,n in q:
                if l: out[l+s]=out.get(l+s,0)+l*n*h
            for t,n in pw:
                if j-l: out[l+t]=out.get(l+t,0)+(j-l)*n*h
        mu[j+2]=out; MQ[j]=sum(out.values())     # MQ[j] = sum of norms of coefficients of Q H_j (degree j+2)
        new={l:val/abs(2*l-(j+2)) for l,val in out.items() if 2*l!=j+2}
        nu[j+2]=new; M[j+2]=sum(new.values()); j+=2
    return nu,mu,M,MQ
if __name__=='__main__':
    nu,mu,M,MQ=majorants(42,2,2,1,2)
    for j in sorted(M): print(j, float(M[j]), float(MQ.get(j,0)), float(mu[j][j//2]) if j in mu and j//2 in mu[j] else None)
