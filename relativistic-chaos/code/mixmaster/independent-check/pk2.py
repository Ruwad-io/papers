import os
import sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pk import *
R=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificats', 'certif_c1', 'resume.json'))); Hs=R['hsets']
z=np.array(Hs['M']['z'])
for h in [4e-4,2e-4,1e-4,5e-5]:
    su,m,T=PK(1.0,z[0],z[1],12,h=h); print(h, repr(norm(Hs['N2'],su)), repr(su))
