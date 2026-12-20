"""Proof that the component X (B=0, A=3conj(C), |D|=2|C|) consists of centres:
explicit invariant quartic f with cofactor 4|C|... (C-real frame, C=c>0 scaled to c=1)."""
import sympy as sp
z,w,d1,d2=sp.symbols('z w d1 d2')
D=d1+sp.I*d2; Db=d1-sp.I*d2
zd=sp.I*z+3*z**3+z*w**2+D*w**3
wd=-sp.I*w+3*w**3+z**2*w+Db*z**3
f=1-2*sp.I*z**2+2*sp.I*w**2-2*d2*z*w+6*z**2*w**2-2*D*z*w**3-2*Db*z**3*w+D**2*w**4/4+Db**2*z**4/4
res=sp.expand(sp.diff(f,z)*zd+sp.diff(f,w)*wd-4*(z**2+w**2)*f)
r=sp.Poly(res,z,w)
print('X f - 4(z^2+w^2) f  mod (|D|^2-4):', [sp.rem(sp.expand(c),d1**2+d2**2-4,d1) for c in r.coeffs()])
div=sp.expand(sp.diff(zd,z)+sp.diff(wd,w)); print('divergence =',sp.factor(div))
