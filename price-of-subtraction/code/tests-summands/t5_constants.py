"""Numerical facts used in Sections 3-4 (exact or floating point with margin):
 (1) ln(t!)/t <= u(t) := ln t - 1 + (1 + ln(t)/2)/t for integers 1 <= t <= 10^5; u increasing and concave on [1, 10^6];
 (2) the cut-path constants: for mu <= 1/10 and td >= 20, 2(1-mu)(2/15)/(1+mu) > 1/6 and 2/(3td) <= 1/30;
 (3) rho(d) = ln(d/e) - max{(23/24) u(d), u(11d/12 + 1/24)} > 0 at d = 402 (and the least d with rho > 0);
 (4) the least prime p = 1 mod 4 with 2 sqrt(p) <= (p+1)/10 (LPS degree d = p + 1);
 (5) the expander rate of Prop. 3.4 (t = 0): r = ln(d/e) - u(5d/9 + 4 lambda/9) for projective planes and LPS graphs
     (van der Waerden lower bound; compare the Schrijver form S(d) used in the paper)."""
import math
from math import lgamma, log, sqrt, e

def u(t): return log(t) - 1 + (1 + 0.5 * log(t)) / t
npass = 0
def ok(m):
    global npass; npass += 1; print('PASS', m)

worst = max(lgamma(t + 1) / t - u(t) for t in range(1, 100001)); assert worst <= 1e-12
ok(f'(1) ln(t!)/t <= u(t) for t <= 1e5 (max difference {worst:.2e}; equality at t = 1)')
ts = [1 + i * 0.37 for i in range(1, 2_000_000, 997)]
assert all(1 / t - (1 + log(t)) / (2 * t * t) > 0 for t in ts) and all(0.5 + log(t) - t < 0 for t in ts)
ok("(1) u'(t) = 1/t - (1 + ln t)/(2t^2) > 0 and u''(t) = (1/2 + ln t - t)/t^3 < 0 on a grid of [1, 7.4e5]")
mu = 0.1; val = 2 * (1 - mu) * (2 / 15) / (1 + mu); assert val > 1 / 6 and 2 / (3 * 20) <= 1 / 30
ok(f'(2) 2(1-mu)(2/15)/(1+mu) = {val:.4f} > 1/6 at mu = 1/10 (decreasing in mu)')
def rho(d): return log(d / e) - max(23 / 24 * u(d), u(11 * d / 12 + 1 / 24))
assert rho(402) > 0
dmin = next(d for d in range(3, 10000) if rho(d) > 0)
ok(f'(3) rho(402) = {rho(402):.5f} > 0; least d with rho(d) > 0 is {dmin}; rho -> ln(12/11) = {log(12/11):.5f}')
def isprime(p): return p > 1 and all(p % q for q in range(2, int(sqrt(p)) + 1))
p = next(p for p in range(5, 10000) if isprime(p) and p % 4 == 1 and 2 * sqrt(p) <= (p + 1) / 10)
assert p == 401
ok(f'(4) least prime p = 1 mod 4 with 2 sqrt(p) <= (p+1)/10: p = {p} (d = {p+1}, 2 sqrt(p) = {2*sqrt(p):.3f})')
def r_exp(d, lam): return log(d / e) - u(5 * d / 9 + 4 * lam / 9)
for q in (9, 16, 64, 256):
    print(f'      projective plane q={q}: d={q+1}, lambda=sqrt(q): rate {r_exp(q+1, sqrt(q)):.4f}')
for pp in (13, 401):
    print(f'      LPS p={pp}: d={pp+1}, lambda<=2sqrt(p): rate {r_exp(pp+1, 2*sqrt(pp)):.4f}')
assert r_exp(402, 2 * sqrt(401)) > 0 and r_exp(10, 3) > 0
ok('(5) the expander rate is positive for the projective plane of order 9 and for LPS with p = 401')
print(f'ALL PASS ({npass} checks)')
