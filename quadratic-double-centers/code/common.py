"""Non-rigorous numerical checks for the note (not part of any proof).
D: upper displacement at far height 1/p; low: lower displacement at far height -1/q; K: predicted constant."""
import numpy as np
from scipy.integrate import solve_ivp
def D(p,A,B,u,e1,w):
    # equilibrium-free: far point (0,1/p), forward/back to near x=0; inverted coords unnecessary for moderate p
    f=lambda s,z:[ (lambda x,y,n:[((B-2)/4+e1*x+(1-B)*y+A*x*x+w*x*y+B*y*y)/n,(u-2*x*y)/n])(z[0],z[1],(1+z[0]**2+z[1]**2)**.5)][0]
    g=lambda s,z:[-q for q in f(s,z)]
    out=[]
    for h,d in ((f,-1),(g,1)):
        ev=lambda s,z:z[0]
        ev.terminal=True; ev.direction=d
        r=solve_ivp(h,(0,400),[0,1/p],method='DOP853',rtol=1e-12,atol=1e-14,events=ev,first_step=1e-4)
        out.append(r.y_events[0][0][1])
    return out[0]-out[1]
from scipy.optimize import brentq
s=lambda p:1/(1/p+p/4+1)
V=lambda p:-s(p)/4
W=lambda p:-.5*s(p)**2*np.log(1/(2*s(p)))/(1-2*s(p))
def K(a,b):
    dV=(V(b)-V(a));T=-(W(b)-W(a))/dV
    F=V(a)*V(b)*(W(b)/V(b)-W(a)/V(a))/dV
    return T,F
def roots(f,g):
    y=[f(p) for p in g];return [brentq(f,g[i],g[i+1],xtol=1e-11) for i in range(len(g)-1) if y[i]*y[i+1]<0]
def low(q,A,B,u,e1,w):
    # q is the true lower inverse height (section at y=-1/q); in the reflected chart it is q/L^2
    q=q*(2-B)/B
    # reflect y->-y scaled: y=-Y/m, choose affine map to normal form: A'=A,B'=2-B
    L=np.sqrt(B/(2-B)); # X=Lx,Y=-L^2 y,T=t/L   gives X'=L^2 x' , Y'=-L^3 y'
    def f(s,z):
        X,Y=z;x=X/L;y=-Y/L**2;n=(1+X*X+Y*Y)**.5
        return [L*L*((B-2)/4+e1*x+(1-B)*y+A*x*x+w*x*y+B*y*y)/n,-L**3*(u-2*x*y)/n]
    # orientation: X' has sign as in upper chart
    out=[]
    for sg,d in ((1,-1),(-1,1)):
        ev=lambda s,z:z[0]
        ev.terminal=True;ev.direction=d
        r=solve_ivp(lambda s,z:[sg*k for k in f(s,z)],(0,400),[0,1/q],method='DOP853',rtol=1e-11,atol=1e-14,events=ev,first_step=1e-4)
        out.append(r.y_events[0][0][1])
    return out[0]-out[1]
