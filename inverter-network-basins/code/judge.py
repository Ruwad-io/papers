"""Exact judge (standard library only, rational arithmetic, no trigonometry).
Checks, for the exact binary64 data of res/<case>.json:
 (A) every directed coupling W=V_i conj(Y_ij V_j) has -Im W>0 and |Re W| <= T(-Im W), i.e. |a_ij|<=atan T;
 (0) tau, m, x > 0 and 0 < sigma <= 1;
 (B) the coupling pattern is symmetric and connected;
 (C) tau_i m_i |E_i||V_i|/x_i (1+sigma)^2 <= 1 for every inverter.
Conclusion: basin radius r = pi-2 atan T = 2 atan(1/T)."""
import sys,json,math,time
from fractions import Fraction as Q
h=lambda s:Q(float.fromhex(s))
def judge(d):
    if d['T'] is None: return False,'an edge has angle >= 90 degrees'
    T=h(d['T']); V=[(h(a),h(b)) for a,b in d['V']]; adj=[[] for _ in V]; S=set()
    def edge(vi,vj,g,b):
        ir,ii=g*vj[0]-b*vj[1],g*vj[1]+b*vj[0]                # I=Y Vj
        re,im=vi[0]*ir+vi[1]*ii,vi[1]*ir-vi[0]*ii             # Vi conj(I)
        return -im>0 and abs(re)<=T*(-im)
    for i,j,g,b in d['edges']:
        if not edge(V[i],V[j],h(g),h(b)): return False,f'edge {i}-{j}'
        adj[i].append(j); S.add((i,j))
    if any((j,i) not in S for i,j in S): return False,'pattern'
    seen={0};st=[0]
    while st:
        for j in adj[st.pop()]:
            if j not in seen: seen.add(j);st.append(j)
    if len(seen)<len(V): return False,'not connected'
    tau=h(d['tau']);s=Q(*d['sigma']);w=Q(0)
    if not(tau>0 and 0<s<=1): return False,'signs'
    for k,er,ei,x,m in d['gfm']:
        E=(h(er),h(ei));x=h(x);m=h(m)
        if not(x>0 and m>0 and edge(E,V[k],Q(0),1/x) and edge(V[k],E,Q(0),1/x)): return False,f'coupling {k}'
        q=(tau*m/x)**2*(E[0]**2+E[1]**2)*(V[k][0]**2+V[k][1]**2)*(1+s)**4
        if q>1: return False,f'filter {k}'
        w=max(w,q)
    return True,dict(r_deg=math.degrees(2*math.atan(1/float(T))),filter_margin=math.sqrt(w))
if __name__=='__main__':
    for nm in sys.argv[1:]:
        d=json.load(open(f'res/{nm}.json'));t=time.time();ok,i=judge(d);g=len(d['gfm'])
        print(f"{nm:17s} {'CERTIFIED' if ok else 'not certified':13s} buses {d['n']:5d} inverters {g:4d} states {d['n']+2*g:5d} lines {len(d['edges'])//2:5d} {i} {time.time()-t:.1f}s",flush=True)
