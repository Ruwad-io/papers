// The engine shared by the programs for (C4) to (C11): table of cells, double-double orbits, thin bands, certified
// covering of the folds, certified computation of a small arc of leaf that starts at a fold.
//
// NOTATION. m = slope of the leaf; sigma = inverse slope of the contracted direction; D=(m-.3 sigma(E(F q)))/2.8-x; a
// fold is a zero of D with |x|<=.12, |m|<=1/4, sigma in [.27,.46]. Along an orbit
//   DF^(j-1)(1,0) = W_j (1,tau_j),   DF^(j-1)(0,1) = S_j W_j (1,tau_j) + B_j (0,1),   dx_j/ds = W_j a_j.
//
// CONTENTS.
//   outside_cones            test used to enclose E(q), with the reason for it
//   T, read_table            the table written by ../c2c3/c2.rs
//   pull_back                preimage of an arc of directions
//   D2, step, step_back      double-double numbers and orbits; each step adds the absolute error RHO=1e-28, which is
//                            larger than the true error (<1e-30)
//   J                        value and first two derivatives by s
//   S, Fe                    band of points, and leaf through it: slope m, y''(s)=k+k1 s+rest with |rest|<=K2 (C4)(2)
//   Mo::past                 past of a band and slope of the leaf, from condition (H)
//   Mo::follow               images of the arc s in [sa,sb] of the leaf through a point of the band
//   Mo::sig                  enclosure of sigma(E(F q_j))
//   Mo::tighten, cover_folds the list of the bands that contain every fold
//
// ERROR TERMS. Rounding (interval.rs), RHO in the orbits, K2 in the second derivative of the leaf.
//
// An error in this file would affect all facts (C4) to (C11), and the 7-step statement of (C2).

#[path = "../c2c3/interval.rs"]
pub mod interval;
pub use interval::*;
use std::convert::TryInto;

/// True if no direction of the oriented arc a (in sigma) has its slope in [lo,hi], the hull of the
/// cones touched at this time.
/// Reason for this test: E(q) is a direction that is outside every cone met up to a time t, and t is
/// as large as possible (at most 40). An arc of directions outside the cones at time n, pulled back
/// to q, certainly contains E(q) only if it is also outside the cones at all the times in between.
/// When this fails, the time n is not used.
pub fn outside_cones(a: (f64, f64), lo: f64, hi: f64) -> bool {
    if lo > hi {
        return true;
    }
    let d = |s: f64| {
        let p = 1. / s;
        p < lo - 1e-12 || p > hi + 1e-12
    };
    if !d(a.0) || !d(a.1) {
        return false;
    }
    // both ends are outside; the arc must not contain the cone either: test one direction of the cone
    let m = 0.5 * (lo + hi);
    if m == 0. {
        return a.0 <= a.1;
    }
    let s = 1. / m;
    if a.0 <= a.1 {
        !(a.0 <= s && s <= a.1)
    } else {
        !(s >= a.0 || s <= a.1)
    }
}
// ---------- table written by c2 ----------
#[derive(Clone, Copy)]
pub struct Cell {
    pub z: bool,
    pub lo: f64,
    pub hi: f64,
    pub kap: f64,
    pub r: f64,
}
pub struct T {
    pub h: f64,
    nx: i32,
    ny: i32,
    x0: i32,
    y0: i32,
    num: Vec<i32>,
    pub ce: Vec<Cell>,
    pub pos: Vec<(f64, f64)>,
}
/// reads the table written by c2
pub fn read_table(p: &str) -> T {
    let b = std::fs::read(p).unwrap();
    let i = |o: usize| i32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let f = |o: usize| f64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    let (k, nx, ny, x0, y0, n) = (i(0), i(8), i(12), i(16), i(20), i(24) as usize);
    let h = 2f64.powi(-k);
    let mut t = T { h, nx, ny, x0, y0, num: vec![-1; (nx * ny) as usize], ce: vec![], pos: vec![] };
    for q in 0..n {
        let o = 36 + q * 44;
        let (ix, iy) = (i(o), i(o + 4));
        t.num[(iy * nx + ix) as usize] = q as i32;
        t.pos.push(((ix + x0) as f64 * h, (iy + y0) as f64 * h));
        t.ce.push(Cell { z: i(o + 8) != 0, lo: f(o + 12), hi: f(o + 20), kap: f(o + 28), r: f(o + 36) });
    }
    t
}
impl T {
    /// applies op to the cells of the covering that the box touches; false if there are too many cells
    pub fn for_cells<F: FnMut(&Cell)>(&self, x: I, y: I, mut op: F) -> bool {
        let g = |x: f64| (x / self.h).floor().clamp(-1e8, 1e8) as i32;
        let (a, c, p, q) = (
            (g(x.lo) - self.x0).max(0),
            (g(x.hi) - self.x0).min(self.nx - 1),
            (g(y.lo) - self.y0).max(0),
            (g(y.hi) - self.y0).min(self.ny - 1),
        );
        if a > c || p > q {
            return true;
        }
        if (c - a + 1) as i64 * (q - p + 1) as i64 > 4000 {
            return false;
        }
        for j in p..=q {
            for i in a..=c {
                let k = self.num[(j * self.nx + i) as usize];
                if k >= 0 {
                    op(&self.ce[k as usize])
                }
            }
        }
        true
    }
    /// true if the box certainly meets no cell of the covering
    pub fn is_empty(&self, x: I, y: I) -> bool {
        if outside_q(x, y) {
            return true;
        }
        let mut n = 0;
        let ok = self.for_cells(x, y, |_| n += 1);
        ok && n == 0
    }
}
/// the interval [-a,a]
#[inline(always)]
pub fn sym(a: f64) -> I {
    iv(-a, a)
}
/// sigma(E) is certainly outside [0.27,0.46]: an ordinary point, not a fold
pub fn ordinary(sg: I) -> bool {
    sg.hi < 0.27 || sg.lo > 0.46
}
/// sigma(E) is certainly inside [0.27,0.46]: the only case where a point may be dropped or stopped
pub fn surely_fold(sg: I) -> bool {
    sg.lo >= 0.27000000000000002 && sg.hi <= 0.45999999999999996
}
/// preimage of an oriented arc of sigma, from a.0 to a.1 (through infinity if a.0>a.1); same function
/// as in ../c2c3/blocks.rs
pub fn pull_back(c: &C, x: I, a: (f64, f64)) -> Option<(f64, f64)> {
    let (p, q) = a;
    let dp = c.b * pt(p) + c.a28 * x;
    let dq = c.b * pt(q) + c.a28 * x;
    if dp.mig() == 0. || dq.mig() == 0. {
        return None;
    }
    let np = (pt(1.) / dq).lo;
    let nq = (pt(1.) / dp).hi;
    let zero = if p <= q { dp.hi < 0. && dq.lo > 0. } else { dp.hi < 0. || dq.lo > 0. };
    if zero {
        if np > nq {
            Some((np, nq))
        } else {
            None
        }
    } else if np <= nq {
        Some((np, nq))
    } else {
        None
    }
}
// ---------- double-double ----------
#[derive(Clone, Copy, Debug)]
pub struct D2 {
    pub h: f64,
    pub l: f64,
}
/// exact sum of two floats, |a|>=|b|
#[inline(always)]
fn qs(a: f64, b: f64) -> D2 {
    let s = a + b;
    D2 { h: s, l: b - (s - a) }
}
/// exact sum of two floats
#[inline(always)]
fn ts(a: f64, b: f64) -> D2 {
    let s = a + b;
    let t = s - a;
    D2 { h: s, l: (a - (s - t)) + (b - t) }
}
impl D2 {
    /// from a float
    pub fn n(a: f64) -> D2 {
        D2 { h: a, l: 0. }
    }
    #[inline(always)]
    pub fn p(self, o: D2) -> D2 {
        let s = ts(self.h, o.h);
        let t = ts(self.l, o.l);
        let s = qs(s.h, s.l + t.h);
        qs(s.h, s.l + t.l)
    }
    /// opposite
    #[inline(always)]
    pub fn neg(self) -> D2 {
        D2 { h: -self.h, l: -self.l }
    }
    #[inline(always)]
    pub fn f(self, o: D2) -> D2 {
        let p = self.h * o.h;
        let e = self.h.mul_add(o.h, -p) + (self.h * o.l + self.l * o.h);
        qs(p, e)
    }
    /// quotient by a float
    #[inline(always)]
    pub fn d(self, b: f64) -> D2 {
        let q = self.h / b;
        let r = self.p(D2::n(b).f(D2::n(q)).neg());
        let q2 = r.h / b;
        let r = r.p(D2::n(b).f(D2::n(q2)).neg());
        let q3 = r.h / b;
        qs(q, q2).p(D2::n(q3))
    }
    /// enclosing interval
    #[inline(always)]
    pub fn i(self) -> I {
        iv(dn(self.h), up(self.h))
    }
}
/// absolute error allowed at each step of a double-double orbit (the true error is < 1e-30)
pub const RHO: f64 = 1e-28;
/// one step of the map in double-double
pub fn step(x: D2, y: D2) -> (D2, D2) {
    (D2::n(1.).p(x.f(x).f(D2::n(7.)).d(5.).neg()).p(y), x.f(D2::n(3.)).d(10.))
}
/// one step of the inverse map in double-double
fn step_back(x: D2, y: D2) -> (D2, D2) {
    let u = y.f(D2::n(10.)).d(3.);
    (u, x.p(D2::n(-1.)).p(u.f(u).f(D2::n(7.)).d(5.)))
}
// ---------- jets of order 2 in s ----------
#[derive(Clone, Copy, Debug)]
pub struct J {
    pub v: I,
    pub d: I,
    pub e: I,
}
pub const Z0: I = I { lo: 0., hi: 0. };
/// constant jet
#[inline(always)]
fn jc(v: I) -> J {
    J { v, d: Z0, e: Z0 }
}
impl J {
    #[inline(always)]
    fn p(self, o: J, j: bool) -> J {
        if !j {
            return jc(self.v + o.v);
        }
        J { v: self.v + o.v, d: self.d + o.d, e: self.e + o.e }
    }
    #[inline(always)]
    fn f(self, o: J, j: bool) -> J {
        if !j {
            return jc(self.v * o.v);
        }
        J {
            v: self.v * o.v,
            d: self.d * o.v + self.v * o.d,
            e: self.e * o.v + pt(2.) * self.d * o.d + self.v * o.e,
        }
    }
    /// product by a constant
    #[inline(always)]
    fn k(self, c: I, j: bool) -> J {
        if !j {
            return jc(self.v * c);
        }
        J { v: self.v * c, d: self.d * c, e: self.e * c }
    }
    /// inverse
    #[inline(always)]
    fn inv(self, j: bool) -> J {
        let u = pt(1.) / self.v;
        if !j {
            return jc(u);
        }
        let r = self.d * u;
        J { v: u, d: -(r * u), e: (pt(2.) * r.sq() - self.e * u) * u }
    }
}
// ---------- bands ----------
/// band of points {(x+s, y+m s+e) : |s|<=r, |e|<=h}
#[derive(Clone, Copy, Debug)]
pub struct S {
    pub x: D2,
    pub y: D2,
    pub m: f64,
    pub r: f64,
    pub h: f64,
}
/// leaf through the fold: slope m, y''(s)=k+k1 s+rest, |rest|<=K2
#[derive(Clone, Copy, Debug)]
pub struct Fe {
    pub m: I,
    pub k: I,
    pub k1: I,
}
/// (C4)(2), translated from the curvature to the second derivative: |k|<=.274, |k1|<=K1, |rest|<=K2
pub const K1: f64 = 68.;
static K2: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(6.5e-5f64.to_bits());
/// the bound K2 of the rest
pub fn k2() -> f64 {
    f64::from_bits(K2.load(std::sync::atomic::Ordering::Relaxed))
}
/// other value of this bound, for (C6)(8): key k2err=2.0e-4 of c6 and c9_virtual
pub fn set_k2(v: f64) {
    K2.store(v.to_bits(), std::sync::atomic::Ordering::Relaxed)
}

pub enum Pa {
    Empty,
    Vague(f64, f64),
    Good(Fe),
}
pub struct StepJ {
    pub x: I,
    pub y: I,
    pub w: I,
    pub l: I,
    pub tau: I,
    pub a: J,
    pub mu: I,
    pub dx: I,
    pub arc: Option<(f64, f64)>,
    pub zz: bool,
    pub cone: (f64, f64),
    pub cone_hull: (f64, f64),
    pub is_empty: bool,
}
pub struct Mo<'a> {
    pub t: &'a T,
    pub c: C,
}
/// Largest number of preimages that `past` may use, and largest k for which it may use condition (H). They are 70 in all
/// programs except margins.rs, which sets them to 8, so that (C4)(3) also holds for the points of model curves.
pub static PAST: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(70);
pub static PAST_H: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(70);
impl<'a> Mo<'a> {
    /// Past of the band: Empty if a preimage leaves the covering. Slope of the leaf at c: if
    /// |v_n|<=G_n|v_0| (condition (H)), it differs from
    /// M_n(c), the slope of DF^n(1,0) started at F^-n(c), by at most G_n|v_0|/|u_n.y|, u_n=DF^-n(0,1).
    /// M_n is evaluated at s'=0, then by finite increments in s'.
    pub fn past(&self, s: &S) -> Pa {
        let c = &self.c;
        let hh = sym(s.h);
        let mut n = 0;
        let mut xs = [Z0; 72];
        let mut x0 = [Z0; 72];
        let mut rx = [Z0; 72];
        let mut uy = [0f64; 72];
        for round in 0..2 {
            let rr = if round == 0 { sym(s.r) } else { Z0 };
            let mut b = (s.x.i() + rr, s.y.i() + pt(s.m) * rr + hh);
            if round == 0 && self.t.is_empty(b.0, b.1) {
                return Pa::Empty;
            }
            let (mut cc, mut ex, mut ey) = ((s.x, s.y), 0f64, 0f64);
            let (mut r, mut u) = ((pt(1.), pt(s.m)), (pt(0.), pt(1.)));
            let km = if round == 0 { PAST.load(std::sync::atomic::Ordering::Relaxed).min(70) } else { n };
            for k in 1..=km {
                let xp = b.1 / c.b;
                let inv = |w: (I, I)| {
                    let a = w.1 / c.b;
                    (a, w.0 + c.a28 * xp * a)
                };
                r = inv(r);
                u = inv(u);
                cc = step_back(cc.0, cc.1);
                let nx = up(ey * 3.34) + 1e-27;
                let ny = up(up(ex + up(2.81 * cc.0.h.abs() * nx)) + up(1.41 * nx * nx)) + 1e-27;
                ex = nx;
                ey = ny;
                let d = finv(c, b.0, b.1);
                let bb = (cc.0.i() + sym(ex) + r.0 * rr + u.0 * hh, cc.1.i() + sym(ey) + r.1 * rr + u.1 * hh);
                b = match (bb.0.meet(d.0), bb.1.meet(d.1)) {
                    (Some(x), Some(y)) => (x, y),
                    _ => return Pa::Empty,
                };
                if round == 0 {
                    if self.t.is_empty(b.0, b.1) {
                        return Pa::Empty;
                    }
                    if b.0.w() > 0.2 || b.1.w() > 0.2 {
                        break;
                    }
                    n = k;
                    xs[k] = b.0;
                    rx[k] = r.0;
                    uy[k] = u.1.mig();
                } else {
                    x0[k] = b.0
                }
            }
        }
        let w0 = up(1.0625f64.sqrt());
        let mut ml = iv(-0.25, 0.25);
        let mut good = 0;
        for k in (1..=n.min(PAST_H.load(std::sync::atomic::Ordering::Relaxed))).rev() {
            if good >= 4 && k != 13 && k != 12 && k != 21 && k != 20 || uy[k] == 0. {
                continue;
            }
            let g = if k <= 13 { 10. } else { 1e6 * 1e4f64.powi((k / 22) as i32) };
            let (mut mu, mut m0, mut dm) = (Z0, Z0, Z0);
            let mut ok = true;
            for i in (1..=k).rev() {
                let q = mu - c.a28 * xs[i];
                let q0 = m0 - c.a28 * x0[i];
                if q.mig() == 0. || q0.mig() == 0. {
                    ok = false;
                    break;
                }
                dm = -(c.b * (dm - c.a28 * rx[i]) / q.sq());
                mu = c.b / q;
                m0 = c.b / q0;
            }
            if !ok {
                continue;
            }
            let e = sym((pt(up(g * w0)) / pt(uy[k])).hi);
            let m = (m0 + dm * sym(s.r)).meet(mu);
            let m = match m {
                Some(m) => m + e,
                None => return Pa::Empty,
            };
            match ml.meet(m) {
                Some(z) => ml = z,
                None => return Pa::Empty,
            }
            good += 1
        }
        if ml.w() > 0.05 {
            return Pa::Vague(s.r, s.h);
        }
        Pa::Good(Fe { m: ml, k: iv(-0.274, 0.274), k1: sym(K1) })
    }
    /// Follows F^j(q), j=1..n, q=c+(s, m s+int int K), c in the band, s in [sa,sb]. Jets: derivatives in
    /// s.
    pub fn follow(&self, b: &S, fe: &Fe, sa: f64, sb: f64, n: usize, jets: bool, lmax: f64) -> Vec<StepJ> {
        self.follow_from(b, fe, None, sa, sb, n, jets, lmax)
    }
    /// p0: m-2.8x at the fold, if it is known better than from the band (at the fold D=0, so p0=.3
    /// sigma(E(F c)))
    pub fn follow_from(
        &self,
        b: &S,
        fe: &Fe,
        p0: Option<I>,
        sa: f64,
        sb: f64,
        n: usize,
        jets: bool,
        lmax: f64,
    ) -> Vec<StepJ> {
        let c = &self.c;
        let (sm, ds) = (0.5 * (sa + sb), up(up(0.5 * (sb - sa)) + 1e-30));
        let sr = iv(sa, sb);
        let (m0, k0, k10) = (fe.m.mid(), fe.k.mid(), fe.k1.mid());
        let sd = D2::n(sm);
        let sd2 = sd.f(sd);
        let mut cx = b.x.p(sd);
        let mut cy = b.y.p(sd.f(D2::n(m0))).p(sd2.f(D2::n(0.5 * k0))).p(sd2.f(sd).f(D2::n(k10)).d(6.));
        // mean slope and second derivative: m+kp s, y''=kd
        let e2 = sym(k2());
        let kp = fe.k + fe.k1 * sr * pt(0.5) + e2;
        let kd = fe.k + fe.k1 * sr + e2;
        let q0 = fe.m - c.a28 * (b.x.i() + sym(b.r));
        let p0 = match p0 {
            Some(z) => z.meet(q0).unwrap_or(z),
            None => q0,
        };
        let pj = J { v: p0 + (kp - c.a28) * sr, d: kd - c.a28, e: fe.k1 };
        // distance from F(q) to the centre: component on (1,0) without the term in s'
        let xq = b.x.i() + sym(b.r) + sr;
        let bx = sym(up(b.h + 1e-29))
            + (fe.m - pt(m0)) * sr
            + ((fe.k - pt(k0) + e2) * pt(0.5) + (fe.k1 - pt(k10)) * sr / pt(6.)) * sr.sq();
        let dcs = pt(b.m) - c.a28 * xq;
        let (nx, ny) = step(cx, cy);
        cx = nx;
        cy = ny;
        let (mut al, mut be) = (RHO, RHO);
        let mut w = pt(1.);
        let (mut l1, mut l2) = (Z0, Z0);
        let mut tau = jc(Z0);
        let mut bb = jc(pt(1.));
        let mut s = jc(Z0);
        let mut out: Vec<StepJ> = Vec::with_capacity(n + 1);
        let x0 = xq;
        let y0 = b.y.i()
            + pt(b.m) * sym(b.r)
            + sym(b.h)
            + fe.m * sr
            + (fe.k + fe.k1 * sr / pt(3.) + e2) * sr.sq() * pt(0.5);
        out.push(StepJ {
            x: x0,
            y: y0,
            w: pt(0.),
            l: Z0,
            tau: fe.m,
            a: pj,
            mu: fe.m + kp * sr,
            dx: pt(0.),
            arc: None,
            zz: true,
            cone: (0., 0.),
            cone_hull: (f64::MAX, f64::MIN),
            is_empty: false,
        });
        for j in 1..=n {
            let a = pj.p(s.k(c.b, jets), jets);
            let x1 = w * a.v;
            let start = x1 * sym(ds) + w * (bx + (dcs + c.b * s.v) * sym(b.r)) + w * sym(al);
            let pr = out[j - 1].x;
            let prev = (pr, out[j - 1].y);
            let di = f(c, prev.0, prev.1);
            let x = match (cx.i() + start).meet(di.0) {
                Some(z) => z,
                None => break,
            };
            let y = c.b * pr;
            let _ = di.1;
            if x.w() > lmax {
                break;
            }
            let x2 = if jets { w * (l1 * a.v + a.d) } else { Z0 };
            let xj = J { v: x, d: x1, e: x2 };
            let mu = tau.v + c.b * bb.v / (w * a.v);
            let (mut lo, mut hi, mut z, mut nb) = (f64::MIN, f64::MAX, false, 0);
            let mut cone_hull = (f64::MAX, f64::MIN);
            let ok = self.t.for_cells(x, y, |q| {
                nb += 1;
                if q.z {
                    z = true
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
            let arc = if ok && !z && nb > 0 && lo < hi && lo * hi != 0. {
                Some(((pt(1.) / pt(lo)).lo, (pt(1.) / pt(hi)).hi))
            } else {
                None
            };
            out.push(StepJ {
                x,
                y,
                w,
                l: l1,
                tau: tau.v,
                a,
                mu,
                dx: x1,
                arc,
                zz: z || !ok,
                cone: (lo, hi),
                cone_hull,
                is_empty,
            });
            let q = tau.p(xj.k(-c.a28, jets), jets);
            if q.v.mig() == 0. {
                break;
            }
            let qi = q.inv(jets);
            w = w * q.v;
            if jets {
                let r = q.d * qi.v;
                l1 = l1 + r;
                l2 = l2 + q.e * qi.v - r.sq();
            }
            tau = qi.k(c.b, jets);
            let wi = pt(1.) / w;
            let wij = if jets { J { v: wi, d: -(l1 * wi), e: (l1.sq() - l2) * wi } } else { jc(wi) };
            s = s.p(bb.f(wij, jets), jets);
            bb = bb.f(tau, jets).k(pt(-1.), jets);
            al = up(al + up((be + RHO) / w.mig()));
            be = up(up((be + RHO) * tau.v.mag()) + RHO);
            let (nx, ny) = step(cx, cy);
            cx = nx;
            cy = ny;
        }
        out
    }
    /// sigma(E(F q_j)): directions outside the cones at a time n>=j+3, pulled back to time j+1
    pub fn sig(&self, o: &[StepJ], j: usize) -> Option<I> {
        let mut best: Option<I> = None;
        for n in j + 3..o.len().min(j + 40) {
            if let Some(z) = best {
                if z.w() < 1e-13 {
                    break;
                }
            }
            if let Some(mut a) = o[n].arc {
                let mut ok = true;
                let mut g = true;
                for i in (j + 1..n).rev() {
                    match pull_back(&self.c, o[i].x, a) {
                        Some(z) => a = z,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                    if i >= j + 3 && !outside_cones(a, o[i].cone_hull.0, o[i].cone_hull.1) {
                        g = false
                    }
                }
                if ok && !g {
                    continue;
                }
                if ok && a.0 <= a.1 && best.map(|z| a.1 - a.0 < 0.7 * z.w()).unwrap_or(true) {
                    best = Some(iv(a.0, a.1));
                }
            }
        }
        best
    }
    /// tightens the band around the possible folds; None: there is no fold
    pub fn tighten(&self, s: &mut S) -> Result<Option<(Fe, I)>, (f64, f64)> {
        for round in 0..12 {
            let fe = match self.past(s) {
                Pa::Empty => return Ok(None),
                Pa::Vague(a, b) => return Err((a, b)),
                Pa::Good(z) => z,
            };
            let x = s.x.i() + sym(s.r);
            if x.mig() > 0.12 || fe.m.mig() > 0.25 {
                return Ok(None);
            }
            let o = self.follow(s, &fe, 0., 0., 45, false, 0.12);
            if o.iter().any(|z| z.is_empty) {
                return Ok(None);
            }
            let sg = match self.sig(&o, 0) {
                Some(z) => z,
                None => return Err((s.r, s.h)),
            };
            if ordinary(sg) {
                return Ok(None);
            }
            let tt = (fe.m - self.c.b * sg) / self.c.a28 - s.x.i();
            let z = match tt.meet(sym(s.r)) {
                Some(z) => z,
                None => return Ok(None),
            };
            let nr = up(0.5 * z.w()) + 3e-17;
            let mm = fe.m.mid();
            let dm = (mm - s.m).abs();
            if nr > 0.7 * s.r && dm <= 0.6 * fe.m.w() || round == 11 {
                return Ok(Some((fe, sg)));
            }
            let d = z.mid();
            s.x = s.x.p(D2::n(d));
            s.y = s.y.p(D2::n(d).f(D2::n(s.m)));
            s.h = up(s.h + 1e-29);
            s.r = nr;
            if dm > 0.6 * fe.m.w() || dm * nr < 0.1 * s.h {
                s.h = up(s.h + up(dm * nr)) + 1e-29;
                s.m = mm;
            }
        }
        Err((s.r, s.h))
    }
}
/// the bands from which the covering of the folds starts: the cells of Z with |x|<=0.12
pub fn start_bands(t: &T) -> Vec<S> {
    let hc = t.h / 2.;
    (0..t.ce.len())
        .filter(|&i| t.ce[i].z && t.pos[i].0 <= 0.12 && t.pos[i].0 + t.h >= -0.12)
        .map(|i| {
            let (x, y) = (t.pos[i].0 + hc, t.pos[i].1 + hc);
            let m = (-0.0321 / y).clamp(-0.25, 0.25);
            S { x: D2::n(x), y: D2::n(y), m, r: hc, h: up(hc * (1. + m.abs())) }
        })
        .collect()
}
/// cuts a band into two thinner bands
pub fn split_height(s: &S) -> [S; 2] {
    let h = up(0.5 * s.h) + 1e-29;
    [S { y: s.y.p(D2::n(-0.5 * s.h)), h, ..*s }, S { y: s.y.p(D2::n(0.5 * s.h)), h, ..*s }]
}
/// cuts a band into two shorter bands
pub fn split_length(s: &S) -> [S; 2] {
    let r = up(0.5 * s.r) + 1e-29;
    let d = 0.5 * s.r;
    let g = |d: f64| S { x: s.x.p(D2::n(d)), y: s.y.p(D2::n(d).f(D2::n(s.m))), r, h: up(s.h + 1e-29), ..*s };
    [g(-d), g(d)]
}
/// certified covering of the folds by bands of thickness <=hm: (bands, number examined, undecided)
pub fn cover_folds(mo: &Mo, hm: f64, nf: usize) -> (Vec<(S, Fe, I)>, u64, u64) {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    use std::sync::Mutex;
    let d = start_bands(mo.t);
    let nx = AtomicUsize::new(0);
    let out = Mutex::new((vec![], 0u64, 0u64));
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| loop {
                let i = nx.fetch_add(1, Relaxed);
                if i >= d.len() {
                    break;
                }
                let mut p = vec![d[i]];
                let (mut v, mut n, mut ind) = (vec![], 0u64, 0u64);
                while let Some(mut s) = p.pop() {
                    n += 1;
                    if n > 400000 || s.h < 1e-20 {
                        ind += 1;
                        continue;
                    }
                    match mo.tighten(&mut s) {
                        Ok(None) => {}
                        Ok(Some((fe, sg))) => {
                            if s.h <= hm && s.r <= 5e3 * s.h + 2e-8 && surely_fold(sg) {
                                v.push((s, fe, sg))
                            } else if s.r > 5e3 * s.h + 2e-8 {
                                p.extend(split_length(&s))
                            } else {
                                p.extend(split_height(&s))
                            }
                        }
                        Err((a, b)) => {
                            if a > b && s.r > 1e-15 {
                                p.extend(split_length(&s))
                            } else {
                                p.extend(split_height(&s))
                            }
                        }
                    }
                }
                let mut o = out.lock().unwrap();
                o.0.extend(v);
                o.1 += n;
                o.2 += ind;
            });
        }
    });
    let (mut v, n, ind) = out.into_inner().unwrap();
    v.sort_by(|a, b| (a.0.x.h, a.0.y.h, a.0.y.l).partial_cmp(&(b.0.x.h, b.0.y.h, b.0.y.l)).unwrap());
    (v, n, ind)
}
