// Two functions shared with the program for (C5): continuation of a computation when the image of the leaf becomes
// vertical, and reading of the curvatures certified by (C4).

use crate::engine::*;
/// Continues a computation that Mo::follow has interrupted at step j0 because the image of the leaf
/// becomes vertical: same orbits, vectors instead of slopes.
/// F^j(q)-F^j(centre) = V_j (s-sm+rho) + U_j beta: to move the fold by rho along the band is to move
/// s by rho, up to the difference of the slopes.
/// V, U: images of d/ds and of (1,0) (time 1); beta: horizontal uncertainty at time 1.
pub fn follow_vectors(
    mo: &Mo,
    b: &S,
    fe: &Fe,
    sa: f64,
    sb: f64,
    n: usize,
    lmax: f64,
    mut o: Vec<StepJ>,
) -> Vec<StepJ> {
    let c = &mo.c;
    let j0 = o.len() - 1;
    if j0 < 2 || o[j0].x.w() > 0.25 * lmax || o[j0].dx.mig() == 0. {
        return o;
    }
    let (sm, ds) = (0.5 * (sa + sb), up(up(0.5 * (sb - sa)) + 1e-30));
    let sr = iv(sa, sb);
    let (m0, k0, k10) = (fe.m.mid(), fe.k.mid(), fe.k1.mid());
    let sd = D2::n(sm);
    let sd2 = sd.f(sd);
    let mut cx = b.x.p(sd);
    let mut cy = b.y.p(sd.f(D2::n(m0))).p(sd2.f(D2::n(0.5 * k0))).p(sd2.f(sd).f(D2::n(k10)).d(6.));
    let e2 = sym(k2());
    let beta = sym(up(b.h + 1e-29))
        + (fe.m - pt(m0)) * sr
        + ((fe.k - pt(k0) + e2) * pt(0.5) + (fe.k1 - pt(k10)) * sr / pt(6.)) * sr.sq()
        + (pt(b.m) - o[0].mu) * sym(b.r);
    let dsr = sym(up(ds + b.r));
    let (nx, ny) = step(cx, cy);
    cx = nx;
    cy = ny;
    let (mut al, mut be) = (RHO, RHO);
    for i in 1..j0 {
        al = up(al + up(up(be + RHO) / o[i + 1].w.mig()));
        be = up(up((be + RHO) * o[i + 1].tau.mag()) + RHO);
        let (p, q) = step(cx, cy);
        cx = p;
        cy = q;
    }
    let k = &o[j0];
    let (mut ex, mut ey) = (up(up(k.w.mag() * al) + be), up(up(k.w.mag() * al) * k.tau.mag() + be));
    let (mut v, mut u) = ((k.dx, k.dx * k.mu), (k.w, k.w * k.tau));
    for _ in j0..n {
        let pr = (o[o.len() - 1].x, o[o.len() - 1].y);
        let di = f(c, pr.0, pr.1);
        let df = |w: (I, I)| (w.1 - c.a28 * pr.0 * w.0, c.b * w.0);
        v = df(v);
        u = df(u);
        let nx = up(up(up(2.81 * pr.0.mag().max(cx.h.abs() + 0.02)) * ex) + ey) + RHO;
        ey = up(0.31 * ex) + RHO;
        ex = nx;
        let (p, q) = step(cx, cy);
        cx = p;
        cy = q;
        let x = match (cx.i() + sym(ex) + v.0 * dsr + u.0 * beta).meet(di.0) {
            Some(t) => t,
            None => break,
        };
        let y = match (cy.i() + sym(ey) + v.1 * dsr + u.1 * beta).meet(di.1) {
            Some(t) => t,
            None => break,
        };
        if x.w() > lmax {
            break;
        }
        let tau = if v.0.mig() > 0. {
            v.1 / v.0
        } else if v.1.mig() > 0. {
            iv(dn(v.1.mig() / v.0.mag().max(1e-300)).min(1e200), 1e200)
        } else {
            break;
        };
        let (mut lo, mut hi, mut zz, mut nb) = (f64::MIN, f64::MAX, false, 0);
        let mut cone_hull = (f64::MAX, f64::MIN);
        let ok = mo.t.for_cells(x, y, |q| {
            nb += 1;
            if q.z {
                zz = true
            } else {
                lo = lo.max(q.lo);
                hi = hi.min(q.hi);
                cone_hull.0 = cone_hull.0.min(q.lo);
                cone_hull.1 = cone_hull.1.max(q.hi)
            }
        });
        if !ok {
            cone_hull = (f64::MIN, f64::MAX)
        }
        let is_empty = ok && nb == 0 || outside_q(x, y);
        let arc = if ok && !zz && nb > 0 && lo < hi && lo * hi != 0. {
            Some(((pt(1.) / pt(lo)).lo, (pt(1.) / pt(hi)).hi))
        } else {
            None
        };
        let a = o[0].a;
        o.push(StepJ {
            x,
            y,
            w: u.0,
            l: Z0,
            tau,
            a,
            mu: tau,
            dx: v.0,
            arc,
            zz: zz || !ok,
            cone: (lo, hi),
            cone_hull,
            is_empty,
        });
    }
    o
}
/// curvatures certified by (C4) (../c4c6/c4.rs, LIST): y''(c) of each band; fitted |y'''| <=.245 and
/// rest <=K2 for all of them
pub struct Cb {
    pub v: Vec<[f64; 4]>,
}
impl Cb {
    /// reads x, y and the interval of curvature of each band
    pub fn read_table(f: &str) -> Cb {
        let mut v: Vec<[f64; 4]> = std::fs::read_to_string(f)
            .unwrap()
            .lines()
            .map(|l| {
                let z: Vec<f64> = l.split_whitespace().map(|z| z.parse().unwrap()).collect();
                [z[0], z[2], z[6], z[7]]
            })
            .collect();
        v.sort_by(|a, b| a[0].partial_cmp(&b[0]).unwrap());
        Cb { v }
    }
    /// hull of the curvatures of the neighbouring bands, which contain the band itself
    pub fn k(&self, b: &S) -> Option<I> {
        let d = b.r + 1e-11;
        let i = self.v.partition_point(|z| z[0] < b.x.h - d);
        let mut o: Option<I> = None;
        for z in self.v[i..].iter().take_while(|z| z[0] <= b.x.h + d) {
            if (z[1] - b.y.h - b.m * (z[0] - b.x.h)).abs() <= 1e-13 + 1e-7 * b.r {
                let k = iv(z[2], z[3]);
                o = Some(match o {
                    Some(y) => y.hull(k),
                    None => k,
                })
            }
        }
        o
    }
}
