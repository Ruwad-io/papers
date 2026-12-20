
"""Tetrahedron instance of the Ercsey-Ravasz--Toroczkai solver, autonomous polynomial form.
State z = (s_0..s_3, a_0..a_15).  ds/dt = -grad_s sum_m a_m K_m^2, da_m/dt = a_m K_m,
K_m = (1/8) prod_{l in clause m} (1 - c_ml s_l).
The functions F and JAC are written with +,-,* only, so that they accept floats, numpy arrays,
flint.arb balls, flint.arb_poly or fmpq alike (one source for exploration and for the proof)."""
EQS = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
ROWS = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
CL = []          # clause m: list of (variable, sign)
EQ_OF = []
for e, tri in enumerate(EQS):
    for row in ROWS:
        CL.append(tuple(zip(tri, row))); EQ_OF.append(e)
NS, NA = 4, 16
NZ = NS + NA

def F(z, eighth):
    """eighth: the constant 1/8 in the number type used."""
    s, a = z[:NS], z[NS:]
    ds = [0*s[0] for _ in range(NS)]
    da = []
    for m, cl in enumerate(CL):
        f = [1 - c*s[v] for v, c in cl]
        K = f[0]*f[1]*f[2]*eighth
        da.append(a[m]*K)
        aK = a[m]*K*(2*eighth)
        for l, (v, c) in enumerate(cl):
            P = f[(l+1)%3]*f[(l+2)%3]
            ds[v] = ds[v] + c*(aK*P)
    return ds + da

def JAC(z, eighth):
    """Jacobian dF/dz as a list of rows (NZ x NZ), entries in the number type (zeros as python 0)."""
    s, a = z[:NS], z[NS:]
    J = [[0]*NZ for _ in range(NZ)]
    for m, cl in enumerate(CL):
        f = [1 - c*s[v] for v, c in cl]
        K = f[0]*f[1]*f[2]*eighth
        J[NS+m][NS+m] = K
        for l, (v, c) in enumerate(cl):
            l1, l2 = (l+1)%3, (l+2)%3
            P = f[l1]*f[l2]
            # da_m/ds_v
            J[NS+m][v] = -c*(a[m]*P*eighth)
            # d(ds_v)/da_m = (c/4) K P
            J[v][NS+m] = c*(K*P*(2*eighth))
            # d(ds_v)/ds_j, contribution a_m (c/4) [dK/ds_j P + K dP/ds_j]
            pref = a[m]*(2*eighth)
            # j = v: dK/ds_v = -(c/8) P, dP/ds_v = 0
            J[v][v] = J[v][v] + c*pref*(-c*(P*P*eighth))
            for lj in (l1, l2):
                vj, cj = cl[lj]
                lo = l2 if lj == l1 else l1          # the remaining factor
                Pj = f[l]*f[lo]                      # prod_{l' != lj}
                dK = -cj*(Pj*eighth)
                dP = -cj*f[lo]
                J[v][vj] = J[v][vj] + c*pref*(dK*P + K*dP)
    return J
