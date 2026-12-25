"""Exponents log_3 of the published/claimed bounds for the cap-set capacity gamma_3 = lim r_3(d)^{1/d}.

Writes bounds_table.csv next to this script and prints it.  Sources and status: see RESULT.md.
"""
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS = [
    # (value of gamma_3 bound, source, status)
    (2.0, 'trivial ({0,1}^d)', 'proof'),
    (2.2101, 'Calderbank-Fishburn 1994', 'refereed'),
    (2.2173, 'Edel 2004 (2.2174 in Tyrrell/Tao blog)', 'refereed'),
    (2.218, 'Tyrrell, Discrete Anal. 2023', 'refereed'),
    (2.2202, 'Romera-Paredes et al. (FunSearch), Nature 2024', 'refereed'),
    (2.2203, 'Zhai et al. (X-evolve), arXiv:2508.07932, 2025', 'preprint'),
    (2.2208, 'Naslund, announced (cited in arXiv:2401.12802, 2408.02328)', 'announced'),
    (2.22920646813, 'Lu, arXiv:2611.30110, Nov 2026', 'preprint, unrefereed'),
    (2.229671139787, 'Qian 2026, Tao constants page (replayed 13 Dec 2026)', 'unrefereed'),
    (2.2297163382, 'Donahue 2026, Tao constants page (not confirmed)', 'unrefereed'),
    (2.7551046130236330002, 'Ellenberg-Gijswijt 2017 upper bound = theta_3', 'refereed (upper)'),
    (3.0, 'trivial upper bound', 'proof'),
]

if __name__ == '__main__':
    with open(os.path.join(HERE, 'bounds_table.csv'), 'w') as fh:
        fh.write('gamma,log3_gamma,source,status\n')
        for g, src, st in ROWS:
            line = '%.12g,%.6f,"%s",%s' % (g, math.log(g) / math.log(3), src, st)
            fh.write(line + '\n')
            print(line)
