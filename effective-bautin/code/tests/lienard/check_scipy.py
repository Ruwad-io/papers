"""Third independent integrator (scipy DOP853, double precision, Cartesian system with event detection)
for the N=1 example of hp_examples.py: d(0.015) should agree with mpmath to ~1e-11 relative."""
from scipy.integrate import solve_ivp
a = {1: -0.000144676, 2: 0.5, 3: 1.0, 4: -0.5}
F = lambda x: sum(c * x**k for k, c in a.items())
for r0 in [0.010, 0.0135, 0.014, 0.015]:
    ev = lambda t, z: z[1]; ev.direction = -1
    sol = solve_ivp(lambda t, z: [z[1] - F(z[0]), -z[0]], [1e-3, 7], [r0, 0], method='DOP853',
                    rtol=1e-13, atol=1e-18, events=ev, first_step=1e-4)
    print(f"r0={r0}: d = {sol.y_events[0][-1][0] - r0:.12e}  (return time {sol.t_events[0][-1]-1e-3:.6f})")
