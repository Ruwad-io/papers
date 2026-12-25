"""Exact rational check for the separation radius 1/120 of Theorem 1.1(2) (added by the referee).
An orbit through z1, |z1| <= 1/120, followed in polar form over an angle <= pi/2 to the real axis,
keeps |d log|u|/dtheta| <= omega = (L + Phi R)/(1 - Phi R) while |u| <= R; the radius grows by at most
exp(pi*omega/2) <= 1/(1 - pi*omega/2), which must be <= 120/110 so that the crossing is in |s| <= 1."""
from fractions import Fraction as F
PI = F(22, 7); Phi = F(79, 20); R = F(1, 110); L = Phi * F(1, 360)
omega = (L + Phi * R) / (1 - Phi * R)
x = PI * omega / 2
growth = 1 / (1 - x)
print("pi*omega/2 =", float(x), " growth bound =", float(growth), " needed <=", float(F(120, 110)))
assert x <= F(765, 10000) and growth < F(120, 110)
print("separation radius 1/120: OK")
