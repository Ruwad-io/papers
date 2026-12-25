"""theta_p = min_{0<x<1} (1+x+...+x^{p-1}) / x^{(p-1)/3},  s_p = log_p theta_p.

Usage:  python3 compute_theta.py      (writes theta_table.csv, theta_table.tex, theta_summary.txt
                                        in the folder of this script)

Everything is computed with mpmath at 60 significant digits.
  * For each prime p <= 100: the minimiser x_p (root in (0,1) of sum_i (3i-(p-1)) x^i),
    theta_p, theta_p/p, s_p = log_p theta_p.
  * Closed forms checked: p=2 (theta_2 = 3*2^(-2/3), s_2 = log_2 3 - 2/3) and
    p=3 (theta_3 = (3/8)(207+33 sqrt 33)^(1/3), x_3 = (sqrt 33 - 1)/8).
  * Limit p -> infinity: theta_p/p -> c = min_{t>0} (1-e^{-t}) e^{t/3} / t,
    and theta_p/p = c (1 + t_*/(6p) + O(p^-2)), so
    1 - s_p = log(1/c)/log p - t_*/(6 p log p) + O(1/(p^2 log p)).
  * Monotonicity in p: s_p and theta_p/p evaluated on a fine grid of real p in [2, 1e6].
"""
import os
import mpmath as mp

mp.mp.dps = 60
HERE = os.path.dirname(os.path.abspath(__file__))


def primes_upto(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i in range(n + 1) if s[i]]


def g(x, p):
    """(1+x+...+x^{p-1}) x^{-(p-1)/3}, valid for real p >= 2 via the geometric sum."""
    p = mp.mpf(p)
    return (1 - x ** p) / (1 - x) * x ** (-(p - 1) / 3)


def dlog_g(u, p):
    """d/du log g(e^{-u}, p) for u>0 (x=e^{-u}); its zero is the minimiser."""
    p = mp.mpf(p)
    a = (p - 1) / 3
    # log g = log(1-e^{-pu}) - log(1-e^{-u}) + a u
    return p / mp.expm1(p * u) - 1 / mp.expm1(u) + a


def theta(p):
    """Return (x_*, theta_p) for real p >= 2 (exact minimiser by bisection).

    dlog_g(0+) = (1-p)/2 + (p-1)/3 = -(p-1)/6 < 0, dlog_g(+inf) = (p-1)/3 > 0 and log g(e^{-u})
    is convex in u, so the zero is unique; it lies near t_*/p for large p.
    """
    p = mp.mpf(p)
    lo, hi = mp.mpf('0.01') / p, mp.mpf(100) / p
    assert dlog_g(lo, p) < 0 < dlog_g(hi, p)
    for _ in range(int(mp.mp.prec) + 10):
        mid = (lo + hi) / 2
        if dlog_g(mid, p) < 0:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2
    x = mp.e ** (-u)
    return x, g(x, p)


def theta_poly(p):
    """Independent check for integer p: root of sum_i (3i-(p-1)) x^i in (0,1), then f(x) x^{-a}."""
    coeffs = [3 * i - (p - 1) for i in range(p)][::-1]  # highest degree first
    roots = mp.polyroots(coeffs, maxsteps=400, extraprec=400)
    real = [r.real for r in roots if abs(r.imag) < mp.mpf('1e-40') and 0 < r.real < 1]
    assert len(real) == 1, (p, real)
    x = real[0]
    val = sum(x ** i for i in range(p)) * x ** (-mp.mpf(p - 1) / 3)
    return x, val


def limit_constant():
    """c = min_{t>0} (1-e^{-t}) e^{t/3}/t ; t_* solves 1/(e^t-1) + 1/3 = 1/t."""
    t = mp.findroot(lambda t: 1 / (mp.e ** t - 1) + mp.mpf(1) / 3 - 1 / t, 2.15)
    c = (1 - mp.e ** (-t)) * mp.e ** (t / 3) / t
    return t, c


def main():
    out = []
    P = primes_upto(100)
    rows = []
    for p in P:
        x, th = theta(p)
        x2, th2 = theta_poly(p)
        assert abs(th - th2) < mp.mpf('1e-45'), (p, th, th2)
        s = mp.log(th) / mp.log(p)
        rows.append((p, x, th, th / p, s))

    # closed forms
    th2 = rows[0][2]
    cf2 = 3 * mp.mpf(2) ** (-mp.mpf(2) / 3)
    b = mp.log(3, 2) - mp.mpf(2) / 3
    out.append('p=2: theta_2 = %s ; 3*2^(-2/3) = %s ; diff %s' % (mp.nstr(th2, 30), mp.nstr(cf2, 30), mp.nstr(th2 - cf2, 3)))
    out.append('p=2: s_2 = %s ; b = log2(3)-2/3 = %s ; diff %s ; x_2 = %s' % (
        mp.nstr(rows[0][4], 30), mp.nstr(b, 30), mp.nstr(rows[0][4] - b, 3), mp.nstr(rows[0][1], 20)))
    th3 = rows[1][2]
    cf3 = mp.mpf(3) / 8 * mp.cbrt(207 + 33 * mp.sqrt(33))
    out.append('p=3: theta_3 = %s ; (3/8)(207+33sqrt33)^(1/3) = %s ; diff %s' % (
        mp.nstr(th3, 30), mp.nstr(cf3, 30), mp.nstr(th3 - cf3, 3)))
    out.append('p=3: x_3 = %s ; (sqrt33-1)/8 = %s' % (mp.nstr(rows[1][1], 30), mp.nstr((mp.sqrt(33) - 1) / 8, 30)))
    out.append('p=3: s_3 = log_3 theta_3 = %s ; theta_3/3 = %s' % (mp.nstr(rows[1][4], 30), mp.nstr(th3 / 3, 30)))

    t, c = limit_constant()
    out.append('limit: t_* = %s ; c = lim theta_p/p = %s ; log(1/c) = %s' % (
        mp.nstr(t, 25), mp.nstr(c, 25), mp.nstr(-mp.log(c), 25)))

    # asymptotic check: (theta_p/p / c - 1) * p  -> t_*/6
    out.append('asymptotics: p, theta_p/p, p*(theta_p/(p c) - 1)  [-> t_*/6 = %s]' % mp.nstr(t / 6, 12))
    for p in [101, 1009, 10007, 100003, 10 ** 6 + 3, 10 ** 8 + 7]:
        x, th = theta(p)
        out.append('   p=%-10d theta_p/p=%s  p(J/c-1)=%s  s_p=%s  1-s_p=%s  first-order log(1/c)/log p=%s' % (
            p, mp.nstr(th / p, 15), mp.nstr(p * (th / p / c - 1), 10), mp.nstr(mp.log(th) / mp.log(p), 12),
            mp.nstr(1 - mp.log(th) / mp.log(p), 10), mp.nstr(-mp.log(c) / mp.log(p), 10)))

    # monotonicity on a grid of real p
    mp.mp.dps = 30
    grid = [2 + i * 0.05 for i in range(0, 1961)]          # 2 .. 100
    grid += [100 * 1.005 ** i for i in range(1, 1848)]     # 100 .. ~1e6
    prev_s, prev_J = None, None
    inc_s, dec_J = True, True
    for q in grid:
        _, th = theta(q)
        s = mp.log(th) / mp.log(q)
        J = th / q
        if prev_s is not None:
            if s <= prev_s:
                inc_s = False
            if J >= prev_J:
                dec_J = False
        prev_s, prev_J = s, J
    out.append('monotonicity on %d grid points of real p in [2, %.0f]: s_p increasing: %s ; theta_p/p decreasing: %s' % (
        len(grid), grid[-1], inc_s, dec_J))
    mp.mp.dps = 60

    # tables
    with open(os.path.join(HERE, 'theta_table.csv'), 'w') as fh:
        fh.write('p,x_p,theta_p,theta_p_over_p,s_p\n')
        for p, x, th, J, s in rows:
            fh.write('%d,%s,%s,%s,%s\n' % (p, mp.nstr(x, 20), mp.nstr(th, 20), mp.nstr(J, 20), mp.nstr(s, 20)))
    with open(os.path.join(HERE, 'theta_table.tex'), 'w') as fh:
        fh.write('% generated by compute_theta.py\n')
        half = (len(rows) + 1) // 2
        left, right = rows[:half], rows[half:]
        for i in range(half):
            def cell(r):
                p, x, th, J, s = r
                return '%d & %s & %s & %s' % (p, mp.nstr(th, 10), mp.nstr(J, 6), mp.nstr(s, 8))
            line = cell(left[i]) + ' & ' + (cell(right[i]) if i < len(right) else '& & &')
            fh.write(line + r' \\' + '\n')

    out.append('')
    out.append('p, x_p, theta_p, theta_p/p, s_p')
    for p, x, th, J, s in rows:
        out.append('%3d  %s  %s  %s  %s' % (p, mp.nstr(x, 12), mp.nstr(th, 16), mp.nstr(J, 12), mp.nstr(s, 16)))
    txt = '\n'.join(out)
    with open(os.path.join(HERE, 'theta_summary.txt'), 'w') as fh:
        fh.write(txt + '\n')
    print(txt)


if __name__ == '__main__':
    main()
