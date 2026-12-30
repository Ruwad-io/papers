// Fact (C3) once more, with bounds for the past vectors at the end of a block. They are needed by condition (H) and
// by the hypotheses of (C4); induction.py reads them.
//
// This program is a copy of ../c2c3/blocks.rs with additional statistics: the vector k steps before the last one, the
// first vector, the part of the curvature older than k steps (as a multiple of .3^k), and the least duration of a
// block. The comments below are those of blocks.rs.
//
// STATEMENTS. Points of a leaf that are healthy: condition (H) on the past vectors, slope <=1/4, curvature <=1/4.
//   mode 1: (C3)(1), start in Z at |D|>=2.54e-4. The point leaves Z after at most 36 steps, stretched by >=1.25 (>=5
//           if |D|<=1e-3 at the start), and no vector of the block is longer than 8.7 times the last one. At every
//           arrival at |D|<7e-4 the stretch is >=2.46; at |D|<2.54e-4 there is a stop.
//   mode 2: (C3)(2), start at |D|>=1.5e-4, stops at |D|<2.74e-4, at most 53 steps, stretch >=2.2 (>=5) at the
//           arrivals at |D|<1e-3, domination <=4.5.
//   mode a: (C3'), first part. A = derivative of the logarithm of the stretch: |A|<=60 at the start gives |A|<=80 at
//           the arrivals at |D|<7e-4 and <=60 at the next arrival in Z.
//   mode b: (C3'), second part, start and stops at 1.75e-4; to be run with aarr=96: |A|<=96 at the arrivals.
//   mode v: outside Z there is no passage: |D|>=.031 if |x|<=.12, |slope|<=1/4 and sigma(E) is in [.27,.46].
//   mode d: dD/dx along a leaf, for |D|<=1e-3 and a curvature <=k0.
//
// METHOD. A band is {(xc+s, yc+mc s+e): |s|<=r, |e|<=h}. The bands cover the cells of Z. For each band the past (at
// most 40 preimages) gives the slope of the leaf by condition (H), and the future is followed step by step: position
// in mean value form, intersected with the interval image of the previous box; tangent vector; curvature; A. The
// direction E(q) is enclosed by pulling back an arc of directions outside the cones (function e). A band is dropped if
// its past leaves the covering, settled if the statement is verified, and otherwise cut in two (or at |D|=threshold).
//
// ERROR TERMS. Rounding (interval.rs). The part of the curvature that comes from the start is kept apart ("old part",
// pp); it is multiplied by .3/g^3 at each step.
//
// USAGE.  c3_past table.bin mode threads [bands_max_per_cell] [key=value ...]      used: modes 1 and 2
// OUTPUT. As blocks.rs, plus the two lines "past, ...".
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c2c3/interval.rs"]
mod interval;
use interval::*;
use std::convert::TryInto;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
#[derive(Clone, Copy)]
struct Cell {
    z: bool,
    lo: f64,
    hi: f64,
    kap: f64,
    r: f64,
}
struct T {
    h: f64,
    nx: i32,
    ny: i32,
    x0: i32,
    y0: i32,
    num: Vec<i32>,
    ce: Vec<Cell>,
    pos: Vec<(i32, i32)>,
    ta: f64,
}
#[derive(Clone, Copy, Debug)]
struct S {
    x: f64,
    y: f64,
    m: f64,
    r: f64,
    h: f64,
}
#[derive(Clone, Copy)]
struct P {
    thr: f64,
    stop: f64,
    arr: f64,
    nmax: usize,
    garr: f64,
    garr5: f64,
    darr: f64,
    gfin: f64,
    gfin5: f64,
    dfin: f64,
    a: Option<(f64, f64, f64)>,
    c3: bool,
    k0: f64,
}
type V = (I, I);
/// reads the table written by c2
fn read_table(p: &str) -> T {
    let b = std::fs::read(p).unwrap();
    let i = |o: usize| i32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let f = |o: usize| f64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    let (k, nx, ny, x0, y0, n) = (i(0), i(8), i(12), i(16), i(20), i(24) as usize);
    let ta = f(28);
    let mut t =
        T { h: 2f64.powi(-k), nx, ny, x0, y0, num: vec![-1; (nx * ny) as usize], ce: vec![], pos: vec![], ta };
    for q in 0..n {
        let o = 36 + q * 44;
        let (ix, iy) = (i(o), i(o + 4));
        t.num[(iy * nx + ix) as usize] = q as i32;
        t.pos.push((ix, iy));
        t.ce.push(Cell { z: i(o + 8) != 0, lo: f(o + 12), hi: f(o + 20), kap: f(o + 28), r: f(o + 36) });
    }
    t
}
impl T {
    /// indices of the cells that meet a box; the box may be larger than the grid
    fn rg(&self, b: V) -> (i32, i32, i32, i32) {
        let g = |x: f64| (x / self.h).floor().clamp(-1e8, 1e8) as i32;
        (
            (g(b.0.lo) - self.x0).max(0),
            (g(b.0.hi) - self.x0).min(self.nx - 1),
            (g(b.1.lo) - self.y0).max(0),
            (g(b.1.hi) - self.y0).min(self.ny - 1),
        )
    }
    /// applies op to the cells of the covering that the box touches; false if there are too many cells
    fn for_cells<F: FnMut(&Cell)>(&self, b: V, mut op: F) -> bool {
        let (a, c, p, q) = self.rg(b);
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
    fn is_empty(&self, b: V) -> bool {
        if outside_q(b.0, b.1) {
            return true;
        }
        let mut n = 0;
        let ok = self.for_cells(b, |_| n += 1);
        ok && n == 0
    }
}
/// the interval [-a,a]
#[inline]
fn sym(a: f64) -> I {
    iv(-a, a)
}
/// sigma(E) is certainly outside [0.27,0.46]: an ordinary point, not a fold
#[inline]
fn ordinary(sg: I) -> bool {
    sg.hi < 0.27 || sg.lo > 0.46
}
/// certainly inside [0.27,0.46]: the only case where points may be dropped or stopped
#[inline]
fn surely_fold(sg: I) -> bool {
    sg.lo >= 0.27000000000000002 && sg.hi <= 0.45999999999999996
}
/// oriented direction: m=true, slope v/u in z and sg=sign of u; m=false, sigma=u/v in z and sg=sign
/// of v
#[derive(Clone, Copy)]
struct Dir {
    m: bool,
    z: I,
    sg: f64,
}
impl Dir {
    /// slope of the direction
    fn slope(&self) -> I {
        if self.m {
            self.z
        } else {
            pt(1.) / self.z
        }
    }
    /// unit vector of the direction
    fn unit(&self) -> V {
        let n = pt(self.sg) / (pt(1.) + self.z.sq()).sqrt();
        if self.m {
            (n, n * self.z)
        } else {
            (n * self.z, n)
        }
    }
    /// length of a vector w that has this direction
    fn long(&self, w: V) -> I {
        (if self.m { w.0 } else { w.1 }).abs() * (pt(1.) + self.z.sq()).sqrt()
    }
    /// image under DF: slope' = .3/(slope-2.8x), a contraction
    fn step(&self, c: &C, x: I) -> Option<Dir> {
        let (num, d) = if self.m { (c.b, self.z - c.a28 * x) } else { (c.b * self.z, pt(1.) - c.a28 * x * self.z) };
        if d.mig() >= num.mag() && d.mig() > 0. {
            Some(Dir { m: true, z: num / d, sg: if d.lo > 0. { self.sg } else { -self.sg } })
        } else if num.mig() > 0. {
            Some(Dir { m: false, z: d / num, sg: if num.lo > 0. { self.sg } else { -self.sg } })
        } else if d.mig() > 0. {
            Some(Dir { m: true, z: num / d, sg: if d.lo > 0. { self.sg } else { -self.sg } })
        } else {
            None
        }
    }
}
/// largest curvature at the arrival among the cells of Z that are touched (table of c2)
fn t0cel(t: &T, b: V, k: &mut f64) -> bool {
    t.for_cells(b, |q| {
        if q.z {
            *k = k.max(q.kap)
        }
    })
}
/// arc of directions sigma from a.0 to a.1 (through infinity if a.0>a.1), cut into pieces (true,
/// slope) or (false, sigma), all bounded by 1
// p<=q, possibly infinite
fn pieces(a: (f64, f64)) -> Vec<(bool, I)> {
    let mut v = vec![];
    let mut seg = |p: f64, q: f64| {
        let (l, h) = (p.max(-1.), q.min(1.));
        if l <= h {
            v.push((false, iv(l, h)))
        }
        if q > 1. {
            let l = p.max(1.);
            v.push((true, iv(if q.is_finite() { dn(1. / q) } else { 0. }, up(1. / l))))
        }
        if p < -1. {
            let h = q.min(-1.);
            v.push((true, iv(dn(1. / h), if p.is_finite() { up(1. / p) } else { 0. })))
        }
    };
    if a.0 <= a.1 {
        seg(a.0, a.1)
    } else {
        seg(a.0, f64::INFINITY);
        seg(f64::NEG_INFINITY, a.1)
    }
    v.into_iter()
        .flat_map(|(m, z)| {
            (0..16).map(move |i| {
                let g = |i: i32| {
                    if i == 0 {
                        z.lo
                    } else if i == 16 {
                        z.hi
                    } else {
                        z.lo + (z.hi - z.lo) * i as f64 / 16.
                    }
                };
                (m, iv(g(i), g(i + 1)))
            })
        })
        .collect()
}
/// pulls back an oriented arc [p->q] of sigma=u/v: sigma=1/(.3 sigma'+2.8 x)
fn pull_back(c: &C, x: I, a: (f64, f64)) -> Option<(f64, f64)> {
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
/// True if no direction of the oriented arc a (in sigma) has its slope in [lo,hi], the hull of the
/// cones touched at this time.
/// Reason for this test: E(q) is a direction that is outside every cone met up to a time t, and t is
/// as large as possible (at most 40). An arc of directions outside the cones at time n, pulled back
/// to q, certainly contains E(q) only if it is also outside the cones at all the times in between.
/// When this fails, the time n is not used.
fn outside_cones(a: (f64, f64), lo: f64, hi: f64) -> bool {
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
// arc = directions outside the cone (None: unknown)
struct Orb {
    b: Vec<V>,
    w: Vec<V>,
    v: Vec<V>,
    dir: Vec<Option<Dir>>,
    arc: Vec<Option<(f64, f64)>>,
    cone_hull: Vec<(f64, f64)>,
}
enum Res {
    Discard,
    Done,
    Split(Vec<(f64, f64)>),
    Fail(f64, f64, u8),
}
#[derive(Clone, Copy)]
struct Stat {
    nodes: u64,
    bands: u64,
    step: usize,
    gfin: f64,
    gfin5: f64,
    dfin: f64,
    garr: f64,
    garr5: f64,
    darr: f64,
    karr: f64,
    kfin: f64,
    parr: f64,
    sarr: f64,
    aarr: f64,
    afin: f64,
    ndec: u64,
    tmax: usize,
    stops: u64,
    reasons: [u64; 16],
    smin: f64,
    smax: f64,
    geuc: f64,
    pa: [f64; 6],
    nm: [usize; 4],
}
impl Stat {
    /// neutral element of merge
    fn new() -> Self {
        Stat {
            nodes: 0,
            bands: 0,
            step: 0,
            gfin: 9e9,
            gfin5: 9e9,
            dfin: 0.,
            garr: 9e9,
            garr5: 9e9,
            darr: 0.,
            karr: 0.,
            kfin: 0.,
            parr: 0.,
            sarr: 0.,
            aarr: 0.,
            afin: 0.,
            ndec: 0,
            tmax: 0,
            stops: 0,
            reasons: [0; 16],
            smin: 9.,
            smax: -9.,
            geuc: 9e9,
            pa: [0.; 6],
            nm: [999; 4],
        }
    }
    /// joins the statistics of two sets of bands
    fn merge(&mut self, o: &Stat) {
        self.nodes += o.nodes;
        self.bands += o.bands;
        self.ndec += o.ndec;
        self.stops += o.stops;
        self.step = self.step.max(o.step);
        self.tmax = self.tmax.max(o.tmax);
        for (a, b) in [
            (&mut self.gfin, o.gfin),
            (&mut self.gfin5, o.gfin5),
            (&mut self.garr, o.garr),
            (&mut self.garr5, o.garr5),
            (&mut self.smin, o.smin),
            (&mut self.geuc, o.geuc),
        ] {
            *a = a.min(b)
        }
        for (a, b) in [
            (&mut self.dfin, o.dfin),
            (&mut self.darr, o.darr),
            (&mut self.karr, o.karr),
            (&mut self.kfin, o.kfin),
            (&mut self.parr, o.parr),
            (&mut self.sarr, o.sarr),
            (&mut self.aarr, o.aarr),
            (&mut self.afin, o.afin),
            (&mut self.smax, o.smax),
        ] {
            *a = a.max(b)
        }
        for i in 0..16 {
            self.reasons[i] += o.reasons[i]
        }
        for i in 0..6 {
            self.pa[i] = self.pa[i].max(o.pa[i])
        }
        for i in 0..4 {
            self.nm[i] = self.nm[i].min(o.nm[i])
        }
    }
}
struct Ctx<'a> {
    t: &'a T,
    c: C,
    p: P,
    dbg: bool,
    vz: bool,
    dd: bool,
}
impl<'a> Ctx<'a> {
    /// sigma(E(F q_j)): the directions outside the cone at a time n>=j+3 at which F^n is in cells with a
    /// cone, pulled back to time j+1.
    /// The arc taken at time n contains every admissible direction whose time t is >=n. We increase n as
    /// long as the arc becomes clearly shorter.
    fn e(&self, o: &Orb, j: usize) -> Result<(I, usize), usize> {
        let mut best: Option<(I, usize)> = None;
        for n in j + 3..o.b.len() {
            if let Some(z) = best {
                if z.0.w() < 1e-7 || z.0.w() < 3e-3 && n > z.1 + j + 1 + 8 {
                    break;
                }
            }
            if let Some(mut a) = o.arc[n] {
                let mut ok = true;
                let mut g = true;
                for i in (j + 1..n).rev() {
                    match pull_back(&self.c, o.b[i].0, a) {
                        Some(z) => a = z,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                    if i >= j + 3 && !outside_cones(a, o.cone_hull[i].0, o.cone_hull[i].1) {
                        g = false
                    }
                }
                if ok && !g {
                    continue;
                }
                if ok && a.0 <= a.1 {
                    let w = a.1 - a.0;
                    if best.map(|z| w < 0.7 * z.0.w()).unwrap_or(true) {
                        best = Some((iv(a.0, a.1), n - j - 1))
                    }
                }
            }
        }
        match best {
            Some(z) if z.0.w() < 3e-3 => Ok(z),
            Some(z) => Err(j + 1 + z.1),
            None => Err(o.b.len() - 1),
        }
    }
    /// true if one of the arcs (even wide, even through infinity) certainly avoids [0.27,0.46]
    fn avoids(&self, o: &Orb, j: usize) -> bool {
        for n in j + 3..o.b.len().min(j + 16) {
            if let Some(mut a) = o.arc[n] {
                let mut ok = true;
                let mut g = true;
                for i in (j + 1..n).rev() {
                    match pull_back(&self.c, o.b[i].0, a) {
                        Some(z) => a = z,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                    if i >= j + 3 && !outside_cones(a, o.cone_hull[i].0, o.cone_hull[i].1) {
                        g = false
                    }
                }
                if ok && !g {
                    continue;
                }
                if ok && (if a.0 <= a.1 { a.1 < 0.27 || a.0 > 0.46 } else { a.1 < 0.27 && a.0 > 0.46 }) {
                    return true;
                }
            }
        }
        false
    }
    /// one band: past, slope of the leaf, start condition, then the block step by step; settles the band or
    /// says how to cut it
    fn process(&self, s: &mut S, st: &mut Stat, recentered: bool) -> Res {
        let (t, c, p) = (self.t, &self.c, &self.p);
        let (rr, hh) = (sym(s.r), sym(s.h));
        let b0 = (pt(s.x) + rr, pt(s.y) + pt(s.m) * rr + hh);
        let (mut z, mut hz, mut cl, mut ch) = (false, false, f64::MAX, f64::MIN);
        if !t.for_cells(b0, |q| {
            if q.z {
                z = true
            } else {
                hz = true;
                cl = cl.min(q.lo);
                ch = ch.max(q.hi)
            }
        }) {
            return Res::Fail(s.r, s.h, 0);
        }
        if self.vz {
            if !hz || b0.0.mig() > 0.12 {
                return Res::Discard;
            }
        } else if !z {
            return Res::Discard;
        }
        // past: drop the band if a preimage leaves the covering; slope of the leaf from condition (H)
        let mut ml = iv(-0.25, 0.25);
        let (mut cc, mut r, mut u, mut b) = ((pt(s.x), pt(s.y)), (pt(1.), pt(s.m)), (pt(0.), pt(1.)), b0);
        let w0 = up((1.0625f64).sqrt());
        let mut ext = (s.r, s.h);
        for k in 1..=40usize {
            let xp = b.1 / c.b;
            let inv = |w: V, x: I| -> V { (w.1 / c.b, w.0 + c.a28 * x * w.1 / c.b) };
            r = inv(r, xp);
            u = inv(u, xp);
            cc = finv(c, cc.0, cc.1);
            let bb = (cc.0 + r.0 * rr + u.0 * hh, cc.1 + r.1 * rr + u.1 * hh);
            let d = finv(c, b.0, b.1);
            b = match (bb.0.meet(d.0), bb.1.meet(d.1)) {
                (Some(x), Some(y)) => (x, y),
                _ => return Res::Discard,
            };
            if t.is_empty(b) {
                return Res::Discard;
            }
            if self.vz {
                continue;
            }
            let g = if k <= 13 { 10. } else { 1e6 * 1e4f64.powi((k / 22) as i32) };
            let e = sym(up(g * w0));
            for (uu, q) in [(u.0, r.0), (u.1, r.1)] {
                if uu.mig() > 0. {
                    let d = (e - q) / uu;
                    match ml.meet(pt(s.m) + d) {
                        Some(z) => ml = z,
                        None => return Res::Discard,
                    }
                }
            }
            ext = (r.0.mag().max(r.1.mag()) * s.r, u.0.mag().max(u.1.mag()) * s.h);
            if b.0.w() > 0.2 || b.1.w() > 0.2 {
                break;
            }
        }
        if self.vz {
            ml = match ml.meet(iv(cl, ch)) {
                Some(z) => z,
                None => return Res::Discard,
            };
            // a passage needs sigma(E) in [0.27,0.46]: D is then in the following interval
            let d = (ml - c.b * iv(0.27, 0.46)) / c.a28 - b0.0;
            if d.mig() >= p.thr {
                st.gfin = st.gfin.min(d.mig());
                st.bands += 1;
                return Res::Done;
            }
        }
        // recentre the slope of the band on the slope of the leaf
        let mm = ml.mid();
        let dm = (mm - s.m).abs();
        if dm * s.r > 0.3 * s.h && !recentered && !self.vz {
            s.h = up(s.h + up(dm * s.r)) + 1e-17;
            s.m = mm;
            return Res::Split(vec![]);
        }
        if !self.vz && ml.w() > 3e-3 && ml.w() > 0.05 * p.thr {
            if ml.w() > 0.02 || s.h > 1e-6 {
                return Res::Fail(ext.0, ext.1, 0);
            }
        }
        // future
        let ju = p.nmax + 45;
        let mut o = Orb {
            b: vec![b0],
            w: vec![(pt(1.), ml.hull(pt(s.m)))],
            v: vec![(pt(0.), pt(1.))],
            dir: vec![Some(Dir { m: true, z: ml.hull(pt(s.m)), sg: 1. })],
            arc: vec![None],
            cone_hull: vec![(f64::MAX, f64::MIN)],
        };
        let mut cc = (pt(s.x), pt(s.y));
        for j in 0..ju {
            let (b, w, v) = (o.b[j], o.w[j], o.v[j]);
            let df = |w: V| -> V { (w.1 - c.a28 * b.0 * w.0, c.b * w.0) };
            let (mut w, v) = (df(w), df(v));
            let di = o.dir[j].and_then(|z| z.step(c, b.0));
            if let Some(z) = di {
                let (p, q) = if z.m { (w.0, w.1) } else { (w.1, w.0) };
                let q = match q.meet(p * z.z) {
                    Some(q) => q,
                    None => return Res::Discard,
                };
                let p = if z.z.mig() > 0. {
                    match p.meet(q / z.z) {
                        Some(p) => p,
                        None => return Res::Discard,
                    }
                } else {
                    p
                };
                w = if z.m { (p, q) } else { (q, p) };
            }
            cc = f(c, cc.0, cc.1);
            let d = f(c, b.0, b.1);
            let nb = match ((cc.0 + w.0 * rr + v.0 * hh).meet(d.0), (cc.1 + w.1 * rr + v.1 * hh).meet(d.1)) {
                (Some(x), Some(y)) => (x, y),
                _ => return Res::Discard,
            };
            if nb.0.w() > 0.12 {
                break;
            }
            if t.is_empty(nb) {
                return Res::Discard;
            }
            let (mut lo, mut hi, mut zz) = (f64::MIN, f64::MAX, false);
            let mut cone_hull = (f64::MAX, f64::MIN);
            let ok = t.for_cells(nb, |q| {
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
            o.cone_hull.push(cone_hull);
            o.arc.push(if ok && !zz && lo < hi && lo * hi != 0. && lo > f64::MIN {
                Some(((pt(1.) / pt(lo)).lo, (pt(1.) / pt(hi)).hi))
            } else {
                None
            });
            o.b.push(nb);
            o.w.push(w);
            o.v.push(v);
            o.dir.push(di);
        }
        let ec = |j: usize, q: u8| {
            let j = j.min(o.b.len() - 1);
            let (w, v) = (o.w[j], o.v[j]);
            Res::Fail(w.0.mag().max(w.1.mag()) * s.r, v.0.mag().max(v.1.mag()) * s.h, q)
        };
        let dj = |j: usize| -> Result<(I, I, I, usize), usize> {
            let (sg, n) = self.e(&o, j)?;
            let m = match o.dir[j] {
                Some(z) => z.slope(),
                None => return Err(j),
            };
            let tt = (m - c.b * sg) / c.a28;
            Ok((tt - o.b[j].0, tt, sg, n))
        };
        // cuts the interval of s where |D_j|>=threshold is possible
        let split = |j: usize, tt: I, threshold: f64| -> Option<Vec<(f64, f64)>> {
            let w = o.w[j].0;
            let v = o.v[j].0 * hh;
            if w.mig() == 0. {
                return None;
            }
            let mut cc = (pt(s.x), pt(s.y));
            for _ in 0..j {
                cc = f(c, cc.0, cc.1);
            }
            let base = cc.0 + v;
            let mut l = vec![];
            // D>=threshold: x<=T-threshold;  D<=-threshold: x>=T+threshold
            let a = (iv(tt.hi, tt.hi) - pt(threshold) - pt(base.lo)).hi;
            let b = (iv(tt.lo, tt.lo) + pt(threshold) - pt(base.hi)).lo;
            // w s <= a  and  w s >= b
            let q = |z: f64, sup: bool| -> f64 {
                let d = pt(z) / w;
                if sup {
                    d.hi
                } else {
                    d.lo
                }
            };
            if w.lo > 0. {
                l.push((-s.r, q(a, true).min(s.r)));
                l.push((q(b, false).max(-s.r), s.r));
            } else {
                l.push((q(a, false).max(-s.r), s.r));
                l.push((-s.r, q(b, true).min(s.r)));
            }
            l.retain(|z| z.0 <= z.1);
            if l.iter().map(|z| z.1 - z.0).sum::<f64>() > 1.9 * s.r {
                None
            } else {
                Some(l)
            }
        };
        // derivative of D along the leaf, by the abscissa, for a curvature <= k0
        if self.dd {
            let (sg, n) = match self.e(&o, 0) {
                Ok(z) => z,
                Err(j) => return ec(j, 1),
            };
            if ordinary(sg) {
                st.stops += 1;
                return Res::Done;
            }
            let d0 = (ml - c.b * sg) / c.a28 - b0.0;
            if d0.mig() > p.thr {
                st.stops += 1;
                return Res::Done;
            }
            let n = n + 1;
            let mut xs = vec![(pt(1.), ml)];
            for i in 0..n {
                let (w, x) = (xs[i], o.b[i].0);
                xs.push((w.1 - c.a28 * x * w.0, c.b * w.0));
            }
            // E(F q) = a constant direction at time n, outside the cone, pulled back; t = derivative of
            // sigma(E(F q)). The recurrence uses angles: no singularity when the direction becomes horizontal. The
            // arc at the start is cut into pieces and we take the hull of the results.
            let mut t: Option<I> = None;
            for (mut m, mut z) in pieces(match o.arc[n] {
                Some(z) => z,
                None => return ec(n, 1),
            }) {
                let mut ph = pt(0.);
                for i in (1..n).rev() {
                    let (x, xp) = (c.a28 * o.b[i].0, c.a28 * xs[i].0);
                    let one = pt(1.) + z.sq();
                    let sl = if !m {
                        let sl = c.b * z + x;
                        ph = -((c.b * ph * one + xp) / (pt(1.) + sl.sq()));
                        Some(sl)
                    } else {
                        let q = c.b + x * z;
                        let dn = z.sq() + q.sq();
                        if dn.lo <= 0. {
                            return ec(i, 1);
                        }
                        ph = -((c.b * ph * one + xp * z.sq()) / dn);
                        if z.mig() > 0. {
                            Some(c.b / z + x)
                        } else {
                            if q.mig() == 0. {
                                return ec(i, 1);
                            }
                            z = z / q;
                            m = false;
                            None
                        }
                    };
                    if let Some(sl) = sl {
                        if sl.mag() <= 1. || sl.mig() == 0. {
                            m = true;
                            z = sl
                        } else {
                            m = false;
                            z = pt(1.) / sl
                        }
                    }
                }
                if m {
                    if z.mig() == 0. {
                        return ec(n, 1);
                    }
                    z = pt(1.) / z
                }
                let v = ph * (pt(1.) + z.sq());
                t = Some(match t {
                    Some(h) => h.hull(v),
                    None => v,
                });
            }
            let t = t.unwrap();
            let one = pt(1.) + ml.sq();
            let mut kz: f64 = 0.045;
            let shown = t0cel(&self.t, b0, &mut kz);
            if !shown {
                return Res::Fail(s.r, s.h, 0);
            }
            let q = (sym(kz.min(p.k0)) * one * one.sqrt() - c.b * t) / c.a28 - pt(1.);
            if q.lo >= -1.067 && q.hi <= -0.933 {
                st.smin = st.smin.min(q.lo);
                st.smax = st.smax.max(q.hi);
                st.bands += 1;
                return Res::Done;
            }
            if self.dbg {
                println!(
                    "D={:.3e},{:.3e} sE={:.5},{:.5} n={n} T={:.5},{:.5} \
dD/dx={:.5},{:.5}",
                    d0.lo, d0.hi, sg.lo, sg.hi, t.lo, t.hi, q.lo, q.hi
                )
            }
            return ec(n, 15);
        }
        if self.vz && self.avoids(&o, 0) {
            st.stops += 1;
            return Res::Done;
        }
        let (d0, t0, sg, n) = match dj(0) {
            Ok(z) => z,
            Err(j) => return ec(j, 1),
        };
        st.tmax = st.tmax.max(n);
        if self.vz {
            if ordinary(sg) {
                st.stops += 1;
                return Res::Done;
            }
            if d0.mig() >= p.thr {
                st.gfin = st.gfin.min(d0.mig());
                st.bands += 1;
                return Res::Done;
            }
            return Res::Fail(s.r, s.h, 15);
        }
        let ord = ordinary(sg);
        if !ord && d0.mig() < p.thr * 0.99 {
            if !surely_fold(sg) {
                return ec(n + 1, 14);
            }
            if d0.mag() < p.thr {
                return Res::Discard;
            }
            {
                return match split(0, t0, p.thr) {
                    Some(l) => Res::Split(l),
                    None => {
                        if ml.w() > 0.3 * sg.w() {
                            Res::Fail(ext.0, ext.1, 2)
                        } else {
                            ec(n + 1, 3)
                        }
                    }
                };
            }
        }
        let small = d0.mig() <= 1e-3;
        let mut gr = pt(1.);
        let l0 = match o.dir[0] {
            Some(z) => z.long(o.w[0]),
            None => return ec(0, 3),
        };
        let mut dom: f64 = 0.;
        let mut grmax = 1f64;
        let mut om = p.k0;
        let tres = d0.mig() <= 3.01e-4;
        let mut ks = pt(0.);
        let mut pp = p.k0;
        let mut sd = pt(0.);
        let cos = |m: I| pt(1.) / (pt(1.) + m.sq()).sqrt();
        let (m0, k0) = (ml, sym(p.k0));
        let c0 = cos(m0);
        let mut aa = match p.a {
            Some(z) => sym(z.0) * c0 + k0 * m0,
            None => pt(0.),
        };
        let mut loc = *st;
        for j in 1..=p.nmax {
            if j >= o.b.len() {
                return ec(j, 4);
            }
            // step j-1 -> j along the tangent
            let x = o.b[j - 1].0;
            let (u, v) = match o.dir[j - 1] {
                Some(z) => z.unit(),
                None => return ec(j - 1, 5),
            };
            let gx = v - c.a28 * x * u;
            let gy = c.b * u;
            let g2 = gx.sq() + gy.sq();
            let g = g2.sqrt();
            if g.lo <= 0. {
                return ec(j - 1, 5);
            }
            let g3 = g * g2;
            let k = ks + sym(pp);
            let a = (gx * (k * (c.a28 * x * v + u) - c.a28 * u.sq()) - gy * (c.b * k * v)) / g2;
            let nks = (c.c084 * u * u.sq() - c.b * ks) / g3;
            let np = (q(63, 25) * u.sq() * (-(k * v)) - c.b * sd) / g3;
            sd = (np - pt(3.) * nks * a) / g;
            ks = nks;
            pp = up((c.b * pt(pp) / g3).hi);
            aa = (aa + a) / g;
            let (lj, m, flat) = match o.dir[j] {
                Some(z) => (z.long(o.w[j]), z.slope(), z.m),
                None => return ec(j, 5),
            };
            gr = match (gr * g).meet(lj / l0) {
                Some(z) => z,
                None => return Res::Discard,
            };
            dom = (up(dom.max(1.) / g.lo)).min(up(grmax / gr.lo));
            grmax = grmax.max(gr.hi);
            let kt = up(ks.mag() + pp);
            om = up(up(om / g3.lo).max(kt));
            let b = o.b[j];
            // arrival near a fold
            if flat && b.0.lo <= 0.12 && b.0.hi >= -0.12 && m.mig() <= 0.25 {
                // otherwise |slope|>=1: not an arrival
                let (d, tt, sg, n) = match dj(j) {
                    Ok(z) => z,
                    Err(i) => return ec(i, 6),
                };
                if d.mig() < p.arr && !ordinary(sg) {
                    loc.tmax = loc.tmax.max(n);
                    loc.smin = loc.smin.min(sg.lo);
                    loc.smax = loc.smax.max(sg.hi);
                    if m.mag() > 0.25 {
                        return ec(j, 7);
                    }
                    let ga = if small { p.garr5 } else { p.garr };
                    let cj = cos(m);
                    let grx = gr * cj / c0;
                    let aax = (aa - (ks + sym(pp)) * m) / cj;
                    if p.c3 {
                        if grx.lo < ga || dom > p.darr {
                            return ec(j, 8);
                        }
                        if kt > 0.25 {
                            return ec(j, 9);
                        }
                        if d.mig() < p.stop && (pp > 5e-5 || sd.mag() > 60.) {
                            return ec(j, 9);
                        }
                    }
                    if let Some(z) = p.a {
                        if aax.mag() > z.1 {
                            return ec(j, 10);
                        }
                        loc.aarr = loc.aarr.max(aax.mag())
                    }
                    if small {
                        loc.garr5 = loc.garr5.min(grx.lo)
                    } else {
                        loc.garr = loc.garr.min(grx.lo)
                    }
                    loc.geuc = loc.geuc.min(gr.lo);
                    loc.darr = loc.darr.max(dom);
                    loc.karr = loc.karr.max(kt);
                    if d.mig() < p.stop {
                        loc.parr = loc.parr.max(pp);
                        loc.sarr = loc.sarr.max(sd.mag())
                    }
                    if d.mig() <= 5.6e-4 {
                        loc.pa[0] = loc.pa[0].max(dom);
                        loc.pa[1] = loc.pa[1].max(up(1. / gr.lo));
                        loc.pa[2] = loc.pa[2].max(om);
                        loc.nm[0] = loc.nm[0].min(j);
                        if tres {
                            loc.nm[1] = loc.nm[1].min(j)
                        }
                    }
                    if d.mig() < p.stop * 0.99 && !surely_fold(sg) {
                        return ec(j + n + 1, 14);
                    }
                    if d.mag() < p.stop && b.0.mag() <= 0.12 && surely_fold(sg) {
                        loc.stops += 1;
                        loc.pa[0] = loc.pa[0].max(dom);
                        loc.pa[1] = loc.pa[1].max(up(1. / gr.lo));
                        loc.pa[2] = loc.pa[2].max(om);
                        loc.nm[0] = loc.nm[0].min(j);
                        if tres {
                            loc.nm[1] = loc.nm[1].min(j)
                        }
                        loc.bands += 1;
                        loc.step = loc.step.max(j);
                        *st = loc;
                        return Res::Done;
                    }
                    if d.mig() < p.stop * 0.99 && b.0.mag() <= 0.12 {
                        match split(j, tt, p.stop) {
                            Some(l) => return Res::Split(l),
                            None => return ec(j, 11),
                        }
                    }
                }
            }
            // end: outside Z, in the cone
            let mut zz = false;
            let mut all_ok = true;
            let mut nz = 0;
            let gf = if small { p.gfin5 } else { p.gfin };
            let (mut kf, mut af) = (0f64, 0f64);
            let ok = t.for_cells(b, |q| {
                if q.z {
                    zz = true
                } else {
                    nz += 1;
                    let mut y = m.lo >= q.lo && m.hi <= q.hi;
                    if p.c3 {
                        y = y && kt <= q.kap && gr.lo >= gf && dom <= p.dfin;
                    }
                    if let Some(z) = p.a {
                        let v = up(up(up(aa.mag() / q.r) + t.ta) * 1.0128 + 0.0265);
                        y = y && v <= z.2 && kt <= q.kap;
                        af = af.max(v)
                    }
                    kf = kf.max(kt / q.kap);
                    all_ok &= y
                }
            });
            if !ok {
                return ec(j, 12);
            }
            if self.dbg {
                if let Ok((d, _, sg, n)) = dj(j) {
                    print!("[D={:.4e},{:.4e} sE={:.4},{:.4} t{n}] ", d.lo, d.hi, sg.lo, sg.hi)
                }
                println!(
                    "j={j} x=[{:.6},{:.6}] width {:.1e} m=[{:.5},{:.5}] \
gr=[{:.4},{:.4}] A=[{:.3},{:.3}] dom={:.3} kt={:.3e} \
pp={:.2e} nz={nz} zz={zz} all_ok={all_ok} kf={kf:.3}",
                    b.0.lo,
                    b.0.hi,
                    b.0.w(),
                    m.lo,
                    m.hi,
                    gr.lo,
                    gr.hi,
                    aa.lo,
                    aa.hi,
                    dom,
                    kt,
                    pp
                );
            }
            if all_ok && nz > 0 && !zz {
                let mut rm = f64::MAX;
                t.for_cells(b, |q| rm = rm.min(q.r));
                loc.pa[3] = loc.pa[3].max(up(dom / rm));
                loc.pa[4] = loc.pa[4].max(up(up(1. / gr.lo) / rm));
                loc.pa[5] = loc.pa[5].max((pt(om) / (pt(rm) * pt(rm) * pt(rm))).hi);
                loc.nm[2] = loc.nm[2].min(j);
                if tres {
                    loc.nm[3] = loc.nm[3].min(j)
                }
                loc.bands += 1;
                loc.step = loc.step.max(j);
                if small {
                    loc.gfin5 = loc.gfin5.min(gr.lo)
                } else {
                    loc.gfin = loc.gfin.min(gr.lo)
                }
                loc.dfin = loc.dfin.max(dom);
                loc.kfin = loc.kfin.max(kf);
                loc.afin = loc.afin.max(af);
                *st = loc;
                return Res::Done;
            }
        }
        ec(p.nmax, 13)
    }
    /// the part a<=s<=b of a band, as a new band
    fn sub_band(&self, s: &S, a: f64, b: f64) -> S {
        let x = s.x + 0.5 * (a + b);
        let d = x - s.x;
        S { x, y: s.y + s.m * d, m: s.m, r: up(0.5 * (b - a)) + 3e-17, h: up(s.h + 2e-16) }
    }
    /// subdivides one cell of the table until every band is settled
    fn search_cell(&self, q: usize, max: usize, worst: &Mutex<Vec<(S, u8)>>) -> Stat {
        let t = self.t;
        let (i, j) = t.pos[q];
        let hc = t.h / 2.;
        let (x, y) = ((i + t.x0) as f64 * t.h + hc, (j + t.y0) as f64 * t.h + hc);
        let m = (-0.0321 / y).clamp(-0.25, 0.25);
        let mut st = Stat::new();
        let mut stack = vec![(S { x, y, m, r: hc, h: up(hc * (1. + m.abs())) }, 0u16)];
        let mut rec = false;
        while let Some((mut s, pr)) = stack.pop() {
            st.nodes += 1;
            if st.nodes as usize > max || pr > 150 {
                st.ndec += 1 + stack.len() as u64;
                worst.lock().unwrap().push((s, 99));
                return st;
            }
            let r = self.process(&mut s, &mut st, rec);
            rec = false;
            match r {
                Res::Discard | Res::Done => {}
                Res::Split(l) => {
                    if l.is_empty() {
                        rec = true;
                        stack.push((s, pr))
                    } else {
                        for (a, b) in l {
                            stack.push((self.sub_band(&s, a, b), pr + 1))
                        }
                    }
                }
                Res::Fail(a, b, w) => {
                    st.reasons[w as usize] += 1;
                    if a.max(b) == 0. || s.r < 1e-13 && s.h < 1e-14 {
                        st.ndec += 1;
                        worst.lock().unwrap().push((s, w));
                        continue;
                    }
                    if a >= b && s.r > 1e-13 || s.h < 1e-14 {
                        stack.push((self.sub_band(&s, -s.r, 0.), pr + 1));
                        stack.push((self.sub_band(&s, 0., s.r), pr + 1))
                    } else {
                        let h = up(s.h * 0.5) + 1.2e-16;
                        stack.push((S { y: s.y - 0.5 * s.h, h, ..s }, pr + 1));
                        stack.push((S { y: s.y + 0.5 * s.h, h, ..s }, pr + 1))
                    }
                }
            }
        }
        st
    }
}
/// reads the options, distributes the cells over the threads, prints the bounds
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let nf: usize = a[3].parse().unwrap();
    let max = a.get(4).map(|s| s.parse().unwrap()).unwrap_or(2000000);
    let base = P {
        thr: 2.54e-4,
        stop: 2.54e-4,
        arr: 7e-4,
        nmax: 36,
        garr: 2.46,
        garr5: 2.46,
        darr: 10.,
        gfin: 1.25,
        gfin5: 5.,
        dfin: 8.7,
        a: None,
        c3: true,
        k0: 0.25,
    };
    let mut p = match a[2].as_str() {
        "1" => base,
        "2" => P { thr: 1.5e-4, stop: 2.74e-4, arr: 1e-3, nmax: 53, garr: 2.2, garr5: 5., darr: 4.5, ..base },
        "a" => P { a: Some((60., 80., 60.)), ..base },
        "b" => P {
            thr: 1.75e-4,
            stop: 1.75e-4,
            arr: 1e-3,
            nmax: 75,
            garr: 2.2,
            garr5: 2.2,
            a: Some((60., 94., 60.)),
            ..base
        },
        "v" => P { thr: 1e-3, ..base },
        "d" => P { thr: 1e-3, k0: 0.1654, ..base },
        _ => panic!(),
    };
    for m in a.iter().skip(5) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "thr" => p.thr = v,
            "stop" => p.stop = v,
            "arr" => p.arr = v,
            "nmax" => p.nmax = v as usize,
            "garr" => p.garr = v,
            "garr5" => p.garr5 = v,
            "darr" => p.darr = v,
            "gfin" => p.gfin = v,
            "gfin5" => p.gfin5 = v,
            "dfin" => p.dfin = v,
            "aarr" => p.a = p.a.map(|z| (z.0, v, z.2)),
            "afin" => p.a = p.a.map(|z| (z.0, z.1, v)),
            "c3" => p.c3 = v > 0.,
            "k0" => p.k0 = v,
            _ => panic!("{k}"),
        }
        println!("parameter changed: {m}")
    }
    let zs: Vec<usize> = (0..t.ce.len())
        .filter(|&i| {
            if a[2] == "v" {
                let x = (t.pos[i].0 + t.x0) as f64 * t.h;
                !t.ce[i].z && x <= 0.12 && x + t.h >= -0.12
            } else {
                t.ce[i].z
            }
        })
        .collect();
    let step = std::env::var("STEP").map(|s| s.parse().unwrap()).unwrap_or(1usize);
    let zs: Vec<usize> = zs.into_iter().step_by(step).collect();
    let dbg = std::env::var("BAND").ok();
    let ct = Ctx { t: &t, c: consts(), p, dbg: dbg.is_some(), vz: a[2] == "v", dd: a[2] == "d" };
    if let Some(z) = dbg {
        let v: Vec<f64> = z.split(',').map(|s| s.parse().unwrap()).collect();
        let mut s = S { x: v[0], y: v[1], m: v[2], r: v[3], h: v[4] };
        let mut st = Stat::new();
        match ct.process(&mut s, &mut st, true) {
            Res::Discard => println!("dropped"),
            Res::Done => println!("done"),
            Res::Split(l) => println!("split {l:?}"),
            Res::Fail(a, b, w) => println!("fail {a:.2e} {b:.2e} reason {w}"),
        };
        return;
    }
    let nx = AtomicUsize::new(0);
    let tot = Mutex::new(Stat::new());
    let worst = Mutex::new(vec![]);
    let td = std::time::Instant::now();
    std::thread::scope(|s| {
        for _ in 0..nf {
            s.spawn(|| loop {
                let i = nx.fetch_add(1, Relaxed);
                if i >= zs.len() {
                    break;
                }
                let r = ct.search_cell(zs[i], max, &worst);
                tot.lock().unwrap().merge(&r);
            });
        }
    });
    let s = tot.into_inner().unwrap();
    println!(
        "mode {}: {} cells of Z, {} bands examined, {} settled, \
of which {} stops, time {:.1} s",
        a[2],
        zs.len(),
        s.nodes,
        s.bands,
        s.stops,
        td.elapsed().as_secs_f64()
    );
    println!("undecided cases = {}", s.ndec);
    if ct.dd {
        println!(
            "dD/dx in [{:.5},{:.5}] on {} bands for |D|<={:e}, \
curvature <= {}; {} bands not concerned (larger |D| or \
ordinary tangency)",
            s.smin, s.smax, s.bands, ct.p.thr, ct.p.k0, s.stops
        );
        for (s, w) in worst.lock().unwrap().iter().take(4) {
            println!("   undecided reason {w} {s:?}")
        }
        return;
    }
    if ct.vz {
        println!(
            "outside Z, |x|<=0.12, |slope|<=1/4, sigma(E) in \
[0.27,0.46]: |D| >= {:.4}; bands with sigma(E) outside \
this interval {}",
            s.gfin, s.stops
        );
        for (s, w) in worst.lock().unwrap().iter().take(4) {
            println!("   undecided reason {w} {s:?}")
        }
        return;
    }
    println!(
        "max step {}; choice of E: t <= {}; sigma(E) at the \
arrivals [{:.4},{:.4}]",
        s.step, s.tmax, s.smin, s.smax
    );
    println!(
        "exit: growth >= {:.4} (>= {:.4} if |D0|<=1e-3), \
domination <= {:.4}, curvature/bound <= {:.4}",
        s.gfin, s.gfin5, s.dfin, s.kfin
    );
    println!(
        "arrivals: growth of the abscissa >= {:.4} (>= {:.4} if \
|D0|<=1e-3), of the length >= {:.4}, domination <= \
{:.4}, curvature <= {:.5}; at the stops old part <= \
{:.2e}, derivative <= {:.2}",
        s.garr, s.garr5, s.geuc, s.darr, s.karr, s.parr, s.sarr
    );
    if p.a.is_some() {
        println!("A: at the arrivals <= {:.3}, at the next arrival in Z <= {:.3}", s.aarr, s.afin);
    }
    println!(
        "past, arrivals at |D|<=5.6e-4: earlier vector/last <= \
{:.4}, first/last <= {:.4}, old curvature: coefficient \
of .3^k <= {:.4}; duration >= {} (>= {} if \
|D0|<=3.01e-4)",
        s.pa[0], s.pa[1], s.pa[2], s.nm[0], s.nm[1]
    );
    println!(
        "past, exits followed by the trip: vector <= {:.4}, \
first <= {:.4}, curvature <= {:.4}; duration in the \
block >= {} (>= {} if |D0|<=3.01e-4)",
        s.pa[3], s.pa[4], s.pa[5], s.nm[2], s.nm[3]
    );
    println!("reasons of the splits {:?}", s.reasons);
    let mut shown = std::collections::HashMap::new();
    for (s, w) in worst.into_inner().unwrap().iter() {
        let e = shown.entry((*w, (s.x * 1e4).round() as i64, (s.y * 1e4).round() as i64)).or_insert((0usize, *s));
        e.0 += 1;
    }
    let mut l: Vec<_> = shown.iter().collect();
    l.sort_by_key(|z| *z.0);
    for (k, v) in l.iter().take(14) {
        println!(
            "   undecided reason {} ({} bands): x={:.17} y={:.17} \
m={:.9} r={:.1e} h={:.1e}",
            k.0, v.0, v.1.x, v.1.y, v.1.m, v.1.r, v.1.h
        );
    }
}
