# Exploratory LP (solver only): transverse penalty T(L) for G(a,b)=(b,0) on Z=[-1,1]^2, l1 norm.
# T(L) = min_{Lip_l1(psi)<=L} max_z [ |a|+|b| - psi(z) + psi(Gz) ]  on a grid of step 1/n.
import sys, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
def T(L, n):
    pts=[(i,j) for i in range(-n,n+1) for j in range(-n,n+1)]
    idx={p:k for k,p in enumerate(pts)}; N=len(pts); t=N
    rows=[];b=[]
    A=lil_matrix((4*N+N, N+1))
    r=0
    for (i,j),k in idx.items():
        for (di,dj) in ((1,0),(0,1)):
            q=(i+di,j+dj)
            if q in idx:
                m=idx[q]
                A[r,k]=1;A[r,m]=-1;b.append(L/n);r+=1
                A[r,k]=-1;A[r,m]=1;b.append(L/n);r+=1
        # |z| - psi(z) + psi(Gz) <= t
        g=idx[(j,0)]
        A[r,k]+=-1;A[r,g]+=1;A[r,t]=-1;b.append(-(abs(i)+abs(j))/n);r+=1
    A=A[:r]
    c=np.zeros(N+1);c[t]=1
    res=linprog(c,A_ub=A.tocsr(),b_ub=b,bounds=[(None,None)]*N+[(None,None)],method='highs')
    return res.fun
for L in [0,0.25,0.5,0.75,1,1.25,1.5,1.75,2]:
    print(L, [round(T(L,n),6) for n in (4,8,16)])
