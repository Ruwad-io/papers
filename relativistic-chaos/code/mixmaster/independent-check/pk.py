import numpy as np, json, sys, subprocess
s3=np.sqrt(3.)
def f(X):
    Sp,Sm,N1,N2,N3=X
    return np.array([2*((N3-N2)**2-N1*(2*N1-N2-N3)), 2*s3*(N3-N2)*(N1-N2-N3), 4*Sp*N1, -2*(Sp+s3*Sm)*N2, -2*(Sp-s3*Sm)*N3])
def rk4(X,h):
    k1=f(X);k2=f(X+h/2*k1);k3=f(X+h/2*k2);k4=f(X+h*k3); return X+h/6*(k1+2*k2+2*k3+k4)
PI=[1,0,0]; PJ=[2,2,1]
def d(X): return np.array([X[3]-X[4],X[2]-X[4],X[2]-X[3]])
def phi(c,s,u):
    N1=c*np.exp(-2*s); R=np.sqrt(1-(N1**2-4*N1*np.exp(s)))
    return np.array([R*u,R*np.sqrt(1-u*u),N1,np.exp(s),np.exp(s)])
def psi(m,X):
    Sp,Sm=X[0],X[1]; L=[4*Sp,-2*Sp-2*s3*Sm,-2*Sp+2*s3*Sm]; i,j=PI[m],PJ[m]
    spn=L[m]/4; smn=(L[j]-L[i])/(4*s3)
    return np.array([(np.log(X[2+i])+np.log(X[2+j]))/2, spn/np.hypot(spn,smn)])
def PK(c,s,u,K,h=2e-4):
    X=phi(c,s,u); t=0; cnt=0; first=True
    while True:
        Y=rk4(X,h); d0,d1=d(X),d(Y)
        for m in range(3):
            if (d0[m]==0 and first and m==0): continue
            if d0[m]*d1[m]<0 or (d1[m]==0):
                # bisection on step size
                a,b=0.,h
                for _ in range(60):
                    mid=(a+b)/2; Z=rk4(X,mid)
                    if d(Z)[m]*d0[m]>0: a=mid
                    else: b=mid
                Z=rk4(X,(a+b)/2); cnt+=1
                if cnt==K: return psi(m,Z), m, t+(a+b)/2
        first=False; X=Y; t+=h
        if t>80: raise Exception("temps")
def norm(H,p):
    z=np.array(H['z']); B=np.array(H['B']); return np.linalg.solve(B,p-z)
if __name__=='__main__':
    cert,cbin=sys.argv[1],sys.argv[2]
    R=json.load(open(cert+'/resume.json')); Hs=R['hsets']
    c=1.0 if R.get('c')=='1' else 3**-1.5
    cargs=['1','1'] if R.get('c')=='1' else ['D1','1']
    for (a,b,K) in [('N0','N0',2),('N0','N1',2),('N1','M',12),('M','N2',12),('N2','N0',2),('N0','N0',1)]:
        for (x,y) in [(0,0),(-1,1),(1,-0.5),(0.3,0.9)]:
            z=np.array(Hs[a]['z'])+np.array(Hs[a]['B'])@np.array([x,y])
            su,m,T=PK(c,z[0],z[1],K)
            mine=norm(Hs[b],su)
            def hl(H): return " ".join("%.17g"%v for v in [H['z'][0],H['z'][1],H['B'][0][0],H['B'][0][1],H['B'][1][0],H['B'][1][1]])
            inp=hl(Hs[a])+"\n"+hl(Hs[b])+"\n%.17g %.17g %.17g %.17g\n"%(x,x,y,y)
            out=subprocess.run([cbin]+cargs+[str(K),"20"],input=inp,capture_output=True,text=True).stdout.split()
            ok = out[0]=='OK' and float(out[1])-1e-6*abs(mine[0])-1e-9<=mine[0]<=float(out[2])+1e-6*abs(mine[0])+1e-9 and float(out[3])-1e-6*abs(mine[1])-1e-9<=mine[1]<=float(out[4])+1e-6*abs(mine[1])+1e-9
            print(f"{a}->{b} K={K} ({x},{y}) plan={m} T={T:.4f} RK4: ({mine[0]:.9g},{mine[1]:.9g})  couvre: {' '.join(out[:5])}  {'coherent' if ok else '<<< ECART'}")
