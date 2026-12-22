from common import *
from multiprocessing import Pool
# sign changes (upper,lower) for random fields of the five-parameter family
def job(seed):
    r=np.random.default_rng(seed);e=10**r.uniform(-2,-1)
    v,w=[r.choice([-1,1])*e*r.uniform(.3,1) for _ in range(2)]
    A=-1+e*r.uniform(-1,1)*r.choice([0,1]);B=v-A;L=np.sqrt(B*(A+2)/(A*(B-2)))
    p1,p2=np.sort(10**r.uniform(-1.2,.2,2));T,F=K(p1,p2);j=r.uniform(.7,1.3,2)
    t=v*w*T*j[0];u=v*w*F*j[1];e1=(t-w)/(2*L)
    g=np.geomspace(2e-4,1.85,30)
    try:
        a=[D(p,A,B,u,e1,w) for p in g];b=[low(p,A,B,u,e1,w) for p in g]
    except IndexError: return None
    c=lambda y:sum(y[i]*y[i+1]<0 for i in range(len(y)-1));return c(a),c(b)
if __name__=='__main__':
    import collections
    with Pool(3) as P: print('random',collections.Counter(P.map(job,range(120),chunksize=4)))
