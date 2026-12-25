# Separate check of the combination method of theorem3.py, at the true noise sigma=5e-7, 81 quadrature points (exact up to degree 5), 80 bits:
# E[W_{j-1}(F z+sigma xi)]-W_j(z), W_j=Re sum b_k e^{(lam_k) s2 j/c1}(f_k+s2 chi_k), compared with the proved bound per turn (ei+e2) H(x) e^{l0 s2 j/c1}.
# usage: NO_COLLIMATOR=1 python3 check_combination.py file.pkl [relative falsification of lam], in the data directory
import sys,pickle,os
from math import perm
from flint import arb,acb,arb_poly,ctx
D_=pickle.load(open(sys.argv[1],'rb'));falsify=float(sys.argv[2]) if len(sys.argv)>2 else 0.
sys.argv=['x','1e-9'];src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_one_turn.py')).read();exec(src[:src.index("tau=.0513")].replace('len(pts)<4','len(pts)<8'))
cl=lambda t:LD(t[0])+1j*LD(t[1]);b=[cl(t) for t in D_['b']];lam=[cl(t) for t in D_['lam']];f=[[[acb(arb(x[0]),arb(x[1])) for x in p] for p in g] for g in D_['f']];hr=np.array([LD(x) for x in D_['hr']])
ctx.prec=560;s_=LD('5e-7');s2=s_*s_;h=s2/c;pire=0
for z in pts:
    zz=Fm(z)+s_*np.sqrt(LD(3))*np.array([K3[:,0]-1j*K3[:,1],K3[:,2]-1j*K3[:,3]]);T1=tout(zz);T0=tout(z);x=T0[0][0][0]/c;H=sum(q*x**i for i,q in enumerate(hr))
    # derivatives of f_k at T0 with 560 bits (the coefficients of f_k cancel strongly when |lam| is large), then Taylor in (dx,dy) with 80 bits
    dx,dy=(T1[0][0]-T0[0][0])/c,(T1[0][1]-T0[0][1])/c;X,Y=[arb(np.format_float_positional(T0[0][q][0]/c,unique=False,precision=30)) for q in(0,1)];inc=[];v0=[]
    fa=lambda n:float(np.prod(np.arange(1,n+1,dtype=float)))
    for k,g in enumerate(f):
        px=[]
        for p in g:
            q=arb_poly([t.real for t in p]);r=arb_poly([t.imag for t in p]);l=[]
            for _ in range(7): l.append((q(X),r(X)));q=q.derivative();r=r.derivative()
            px.append(l)
        De={(i,j):cl([sum((perm(m,j)*Y**(m-j)*px[m][i][u] for m in range(j,len(px))),arb(0)).mid().str(25,radius=False) for u in(0,1)]) for i in range(7) for j in range(7-i)}
        def ta(i,j,x,y,m0=0): return sum(De[i+p-q,j+q]*x**(p-q)*y**q/(fa(p-q)*fa(q)) for p in range(m0,7-i-j) for q in range(p+1))
        chi=lambda x,y,T:sum(q*ta(i,j,x,y)*al/c**(i+j) for q,i,j,al in((1,2,0,T[1][0]),(2,1,1,T[1][1]),(1,0,2,T[1][2]),(1,1,0,T[1][3]),(1,0,1,T[1][4])))
        c0=chi(np.zeros(1),np.zeros(1),T0)[0];w0=De[0,0]+s2*c0;q=lam[k]*(1+falsify)*h;inc.append(((pr*ta(0,0,dx,dy,1)).sum()+s2*((pr*chi(dx,dy,T1)).sum()-c0))-w0*(q+q*q/2+q**3/6));v0.append(w0)
    for i in(1,3,10,40,100,200,299):
        u=LD(D_['us'][i]);e=abs(sum((bk*np.exp((l-lam[0].real)*u)*t).real for bk,l,t in zip(b,lam,inc)))/H
        bo=D_['ei'][i-1]+sum(p*np.exp(q*float(u)) for p,q in D_['e2']);bo=max(bo,D_['ei'][min(i,len(D_['ei'])-1)]+sum(p*np.exp(q*float(u)) for p,q in D_['e2']));pire=max(pire,float(e)/bo)
        if z is pts[0]: print('tau %.2e: gap %.2e, bound %.2e'%(u,e,bo))
print('8 points, 7 times: gap/bound at most %.3g'%pire)
