"""(see region*.py) Exact norms (weights 1, real basis; complex coefficient h = hr + i hi bounded by |hr|+|hi|)
of the coefficients of H_j and of Q H_j, for both regions.  Output: hnorms_reg{1,2}.json
M[j] = sum_l ||h_{l,j-l}||,  MQ[j] = sum_l ||(QH_j)_{l}||  (all coefficients incl. diagonal)."""
import sys, json
from fractions import Fraction as Fr
from alg import *
def nrm(p):
    return sum(abs(Fr(int(c.p),int(c.q))) for c in p.coeffs())
def run(reg,K):
    if reg==1:
        ctx=mkctx(['al1','al2','b1','b2','c','d1','d2']); al1,al2,b1,b2,c,d1,d2=ctx.gens(); Z=ctx.from_dict({})
        v,Hs,QHs=focal_ctx(ctx,(c*al1,c*al2),(b1,b2),(c,Z),(d1,d2),K,keepH=True)
    else:
        ctx=mkctx(['a','ga1','ga2','b1','b2','d1','d2']); a,ga1,ga2,b1,b2,d1,d2=ctx.gens(); Z=ctx.from_dict({})
        v,Hs,QHs=focal_ctx(ctx,(a,Z),(b1,b2),(a*ga1,a*ga2),(d1,d2),K,keepH=True)
    M={j:str(sum(nrm(h[0])+nrm(h[1]) for h in H.values())) for j,H in Hs.items()}
    # QHs[2k+2] is Q H_{2k}; store as MQ[2k]
    MQ={j-2:str(sum(nrm(h[0])+nrm(h[1]) for h in QH.values())) for j,QH in QHs.items()}
    json.dump(dict(M=M,MQ=MQ),open('hnorms_reg%d.json'%reg,'w'),indent=1)
    for j in sorted(Hs): print(reg,j,'%.4g'%float(Fr(M[j])), '%.4g'%float(Fr(MQ.get(j,'0'))))
if __name__=='__main__':
    K=int(sys.argv[1]); run(1,K); run(2,K)
