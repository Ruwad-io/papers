"""Computes the exact Taylor series of the displacement map up to grade G0 (all a_1..a_G0) and stores it
in out/true_G0_G0.pkl.  usage: python3 make_true.py G0   (G0=13 takes ~18 min on one core)"""
import sys, time, pickle
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from trueseries import displacement
G0 = int(sys.argv[1])
t = time.time(); d = displacement(G0, G0)
print('G0', G0, 'time', round(time.time() - t, 1), 's, monomials', len(d))
pickle.dump(d, open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + f'/out/true_{G0}_{G0}.pkl', 'wb'))
