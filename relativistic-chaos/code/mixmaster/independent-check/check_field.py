import numpy as np
s3=np.sqrt(3.)
def f(X):
    Sp,Sm,N1,N2,N3=X
    return np.array([2*((N3-N2)**2-N1*(2*N1-N2-N3)), 2*s3*(N3-N2)*(N1-N2-N3), 4*Sp*N1, -2*(Sp+s3*Sm)*N2, -2*(Sp-s3*Sm)*N3])
def H(X):
    Sp,Sm,N1,N2,N3=X
    return Sp**2+Sm**2+N1**2+N2**2+N3**2-2*(N1*N2+N1*N3+N2*N3)
def V(X): return X[2]*X[3]*X[4]
rng=np.random.default_rng(1)
def dirder(F,X,eps=1e-6): return (F(X+eps*f(X))-F(X-eps*f(X)))/(2*eps)
mx=0
for _ in range(1000):
    X=rng.normal(size=5); X[2:]=np.abs(X[2:])
    mx=max(mx,abs(dirder(H,X))/(1+np.abs(X).max()**3),abs(dirder(V,X))/(1+np.abs(X).max()**4))
print("max |dH/dt|,|dV/dt| (rel) :",mx)
# D3 elements used by psi_m : m -> (k=m, i=PI[m], j=PJ[m]) ; new N1=N_k, N2=N_i, N3=N_j
PI=[1,0,0]; PJ=[2,2,1]
def LS(X):
    Sp,Sm=X[0],X[1]; return [4*Sp,-2*Sp-2*s3*Sm,-2*Sp+2*s3*Sm]
def g(m,X):
    L=LS(X); i,j=PI[m],PJ[m]; N=X[2:]
    return np.array([L[m]/4,(L[j]-L[i])/(4*s3),N[m],N[i],N[j]])
for m in range(3):
    e=0
    for _ in range(200):
        X=rng.normal(size=5); X[2:]=np.abs(X[2:])
        e=max(e,np.abs(g(m,f(X))-f(g(m,X))).max())
    print("plan",m,"commutation g o f = f o g : erreur max",e)
mx=0
for _ in range(2000):
    X=rng.normal(size=5); X[2:]=np.abs(X[2:]); Sp,Sm,N1,N2,N3=X; F=f(X)
    dH=2*Sp*F[0]+2*Sm*F[1]+2*(N1-N2-N3)*F[2]+2*(N2-N1-N3)*F[3]+2*(N3-N1-N2)*F[4]
    dV=F[2]*N2*N3+N1*F[3]*N3+N1*N2*F[4]
    mx=max(mx,abs(dH)/(1+np.abs(X).max()**3),abs(dV)/(1+np.abs(X).max()**4))
print("exact grad: max rel", mx)
