// Virtual folds: used by (C5), (C6), (C8) and (C9)(3).
//
// A leaf stops at a tip F^j(c). We prolong it beyond the tip by F^(j-1)(horizontal line through F(c)). The virtual
// fold c' is the zero of D on this curve. The function below lists, for one band and for a half-width X*, every pair
// (step, virtual fold) at distance less than 3.6e-4 from the tip while the image of the half-hole [c,X*] is shorter
// than 1.2e-3, and returns the prolonged curve as a new band with its own curvature.
//
// ERROR TERMS. The distance between the leaf and its prolongation, certified by ../c5/gap.rs, is added to the band.
// The variation of W along the half-hole is taken as at most .1 % in the formula for the length of its image; this
// length is only used to stop the list, and ../c5/c5.rs checks independently that each pair that it finds is in it.

use crate::engine::*;
use crate::fold_arc::sigb;
/// Certified distance between the true leaf and the prolonged curve (../c5/gap.rs): vertical
/// <=1.1e-21, slopes <=5.7e-16, second derivatives <=1.4e-7.
/// The band and the slope are widened enough to contain the leaf, prolonged up to the fold; the
/// distance of the second derivatives is part of the rest K2.
pub const EH: f64 = 1e-18;
pub const EM: f64 = 1e-15;
pub struct V {
    pub s: S,
    pub fe: Fe,
    pub j: usize,
    pub side: f64,
    pub dist: f64,
}
/// square of a number, as an interval
fn xs2(a: f64) -> I {
    pt(a) * pt(a)
}
/// sigma(E) at a point in plain floating point, by 40 steps back
fn sf(x: f64, y: f64) -> f64 {
    let (mut a, mut b) = (x, y);
    let mut o = [0f64; 40];
    for k in 0..40 {
        let n = 1. - 1.4 * a * a + b;
        b = 0.3 * a;
        a = n;
        o[k] = if a.abs() < 3. { a } else { 1. };
    }
    let mut s = 0.5;
    for k in (0..40).rev() {
        s = 1. / (0.3 * s + 2.8 * o[k]);
    }
    s
}
/// xs: least length of the half-hole at the start (X*); Err(j) if undecided at step j
pub fn list_virtual_folds(mo: &Mo, b: &S, fe: &Fe, xs: f64) -> (Vec<V>, Vec<usize>) {
    if std::env::var("DBGF").ok().map(|v| (v.parse::<f64>().unwrap() - b.x.h).abs() < 2e-12).unwrap_or(false) {
        let o = mo.follow(b, fe, 0., 0., 92, false, 0.02);
        for j in 40..o.len() {
            println!(
                "  F {j} x {:.6} tau {:.4} W {:.3e} half-hole {:.3e}",
                o[j].x.mid(),
                o[j].tau.mid(),
                o[j].w.mid(),
                o[j].w.mid() * 1.4 * xs * xs
            )
        }
    }
    let c = &mo.c;
    let (mut out, mut ind) = (vec![], vec![]);
    let o = mo.follow(b, fe, 0., 0., 92, false, 0.02);
    // certain ends of (C7): end 1, the fold c' is in the image of the half-hole [c,X*]; end 2, length
    // >=4e-3 at least 41 steps after the start and after the last possible passage at <3e-5 from a fold
    let mut end_at = (999usize, 0u8);
    let mut pres = 0usize;
    for i in 2..o.len() {
        let p = &o[i];
        let lh = p.w * pt(0.5) * xs2(xs) * (fe.k + sym(K1 * xs) + sym(k2()) - c.a28) * iv(0.999, 1.001);
        if lh.mig() >= 4.0e-3 && i >= 41 + pres {
            end_at = (i, 2);
            break;
        }
        // distance of the fold, counted towards the image of X*
        if p.x.mig() <= 0.12 && p.tau.mig() <= 0.25 {
            let sg = mo.sig(&o, i);
            let so = match sg {
                Some(z) => z,
                None => iv(0.27, 0.46),
            };
            if !ordinary(so) {
                let d = (p.tau - c.b * so) / c.a28 - p.x;
                let r = if lh.lo > 0. { d } else { -d };
                if r.lo <= up(lh.mag() + 4e-5) && r.hi >= -4e-5 {
                    pres = i
                }
                if sg.map(surely_fold).unwrap_or(false)
                    && p.x.mag() <= 0.12
                    && p.tau.mag() <= 0.25
                    && r.lo > 0.
                    && lh.mig() >= up(1.072 * r.hi) + 1.3e-7
                {
                    end_at = (i, 1);
                    break;
                }
            }
        }
    }
    'j: for j in 2..o.len() {
        let p = &o[j];
        if j >= end_at.0 {
            break;
        }
        if p.x.mig() > 0.12 || p.tau.mig() > 0.25 {
            continue;
        }
        if dn(p.w.mig() * dn(1.2 * dn(xs * xs))) > 1.2e-3 {
            continue;
        }
        let sg = match mo.sig(&o, j) {
            Some(z) => z,
            None => match sigb(mo, p.x, p.y) {
                Some(z) => z,
                None => iv(0.27, 0.46),
            },
        };
        if ordinary(sg) {
            continue;
        }
        let d = (p.tau - c.b * sg) / c.a28 - p.x;
        if d.mig() > 3.85e-4 {
            continue;
        }
        // hull of the prolonged curve for |x-x_j|<=R
        let rr = 7.3e-4;
        let u = up(1.3 * rr / p.w.mig());
        let (mut w, mut f1, mut f2, mut f3) = (pt(1.), Z0, Z0, Z0);
        for i in 1..j {
            let x = o[i].x + sym(u) * w;
            let q = f1 - c.a28 * x;
            if q.mig() == 0. {
                ind.push(j);
                continue 'j;
            }
            let q1 = f2 - c.a28;
            let q2 = f3;
            let v = pt(1.) / q;
            let v2 = v.sq();
            let (g1, g2) = (c.b * v, -(c.b * q1 * v2 * v));
            let g3 = -(c.b * q2 * v2.sq()) + pt(3.) * c.b * q1.sq() * v2.sq() * v;
            f1 = g1;
            f2 = g2;
            f3 = g3;
            w = w * q;
        }
        if dn(w.mig() * u) < rr || f2.mag() > 0.274 {
            ind.push(j);
            continue;
        }
        // centre: numerical zero of D along the curve, in double-double
        let x1 = step(b.x, b.y);
        let mut uu = D2::n(0.);
        let mut pp = x1;
        for _ in 0..12 {
            pp = (x1.0.p(uu), x1.1);
            let (mut t, mut ww) = (0f64, 1f64);
            for _ in 1..j {
                let q = t - 2.8 * pp.0.h;
                ww *= q;
                t = 0.3 / q;
                pp = step(pp.0, pp.1);
            }
            let dd = (t - 0.3 * sf(pp.0.h, pp.1.h)) / 2.8 - pp.0.h;
            if dd.abs() < 2e-16 || dd.abs() > 2e-3 {
                break;
            }
            uu = uu.p(D2::n(dd / ww));
        }
        // the same orbit with its errors: W, slope at the centre
        let mut z = (x1.0.p(uu), x1.1);
        let (mut al, mut be, mut t, mut wc) = (RHO, RHO, Z0, pt(1.));
        for _ in 1..j {
            let xi = z.0.i() + sym(up(up(wc.mag() * al) + be));
            let q = t - c.a28 * xi;
            if q.mig() == 0. {
                ind.push(j);
                continue 'j;
            }
            wc = wc * q;
            let t2 = c.b / q;
            al = up(al + up((be + RHO) / wc.mig()));
            be = up(up((be + RHO) * t2.mag()) + RHO);
            t = t2;
            z = step(z.0, z.1);
        }
        let dist = (z.0.p(o[j].x.mid().into2().neg())).h;
        if up(dist.abs() + up(0.5 * p.x.w())) > 4.2e-4 {
            let far = dn(dist.abs() - up(0.5 * p.x.w()));
            if far > 4.13e-4 {
                continue;
            }
        }
        // the leaf leaves the tip in the direction -sgn(W) (a'<0); if the zero of D is on this side, it is
        // on the leaf or in front of it, not beyond the tip
        if p.x.w() < 1e-3 * dist.abs() + 1e-30 || dist.abs() > p.x.w() {
            if (dist > 0.) == (p.w.hi < 0.) {
                continue;
            }
        }
        let mut pb = 1f64;
        for _ in 1..j {
            pb = up(pb * 0.3)
        }
        let tr = up(up(pb / w.mig()) * up(0.3 * b.r));
        let ex = up(up(wc.mag() * al) + be);
        let m = t.mid();
        let mut s = S { x: z.0, y: z.1, m, r: ex, h: up(up(be + tr) + up(ex * up(t.w()))) + 1e-29 + EH };
        let mut fv = Fe { m: t + f2 * sym(up(ex * 2.)) + sym(EM), k: f2, k1: f3 };
        let oo = mo.follow(&s, &fv, 0., 0., 45, false, 0.12);
        let sg = match mo.sig(&oo, 0) {
            Some(z) => z,
            None => {
                ind.push(j);
                continue;
            }
        };
        let dd = ((fv.m - c.b * sg) / c.a28 - (s.x.i() + sym(ex))).mag();
        if dd > 1e-9 {
            ind.push(j);
            continue;
        }
        if ordinary(sg) {
            continue;
        }
        // |dD/dx|>=.933 on the curve: the true zero is at distance less than d/.93 from the centre
        let r = up(dd / 0.93);
        s.r = up(r + ex);
        s.h = up(s.h + up(up(t.w() * r) + r * r)) + 1e-29;
        fv.m = t + f2 * sym(up(2. * s.r)) + sym(EM);
        if std::env::var("DBGV").is_ok() {
            println!(
                "V end {:?} x {:e} y {:e} m {:.6} r {:.1e} h {:.1e} j \
{j} W {:.4e} {:.4e} D {:.4e} {:.4e} dist {:.4e} x' \
{:.9} m' {:.6} k {:.3} {:.3} k1 {:.2} {:.2} r' {:.1e} \
h' {:.1e}",
                end_at,
                b.x.h,
                b.y.h,
                b.m,
                b.r,
                b.h,
                p.w.lo,
                p.w.hi,
                d.lo,
                d.hi,
                dist,
                s.x.h,
                m,
                f2.lo,
                f2.hi,
                f3.lo,
                f3.hi,
                s.r,
                s.h
            );
        }
        out.push(V {
            s,
            fe: fv,
            j,
            side: if p.w.hi < 0. { 1. } else { -1. },
            dist: dn(dist.abs() - up(0.5 * p.x.w())),
        });
    }
    (out, ind)
}
trait Into2 {
    fn into2(self) -> D2;
}
impl Into2 for f64 {
    fn into2(self) -> D2 {
        D2::n(self)
    }
}
