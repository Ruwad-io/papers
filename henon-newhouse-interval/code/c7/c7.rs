// Fact (C7): returns of the tips and of the half-holes, and the last sentence of (C5)(3).
//
// STATEMENT. For each band and each side the image of the half-hole [c,X*], |c-X*|=H, is followed step by step until a
// certain end. l is the length of the image of the half-hole; z0 is the point of the half-hole at distance 2e-8 from c
// up to step 37 and 1e-11 afterwards. At each step the program checks:
//   (1) a possible fold in the image of [0,3e-9]: never if l<1.2e-3 and the arc [0,1.1e-11] can reach it;
//   (2) step >=22, a fold c' on the side of X*, not certainly in the half-hole, with |D(z0)|<=4.9e-4: the distance from
//       any possible line of c' to the image of [0,1.1e-11] is >=4001.2 H';
//   (3) a fold beyond the tip with l<1.2e-3: the passage is in the list of (C5); after step 31 the image of
//       [0,1.1e-11] is very short there (printed);
//   (4) with l>=1.2e-3, or a fold in the image of [0,1.1e-11]: step >=41, the arc A=[3e-9,H] has not passed at <3e-5
//       from a fold during the last 40 steps, and if l(A)<=4.4e-3 the point 3e-9 is at <=1e-4 from the tip, a passage
//       is certain at this point, |D|<=dmax=5e-4 there, and |D| increases from it towards X*;
//   (5) step >=22, l(half-hole without the end zone)<=4.6e-4, and the tip at |x|<=.13, slope <=.3, or z0 at |x|<=.0935,
//       slope <=.1715: the image of the end zone [0,1.1e-11] is <=1 % of that of the half-hole;
//   (6) if a point of the half-hole (2e-8 at the steps 22 to 31, 1e-11 from step 32 on, and every point of
//       [1e-11,2e-8] at the steps 32 to 37) can be at a passage with |D|<=d0=3e-4, |x|<=.0935, slope <=.1715, then the
//       tip is in the region of the folds with |D|<=dt=3.2e-4 (slope of the prolongation);
//       with d0=8.5e-4, dt=9.4e-4, last=37: second part of (C5)(4), for the point at 2e-8 at the steps 22 to 37;
//   (A) until the end A remains at >2e-9 from every fold.
// Ends: 1, a fold certainly in the image of ]1.1e-11,H]; 2, one of the arcs A, [H/2,H], [3e-9,H/2] is longer than
// 4e-3, 41 steps after the start and after its last passage at <3e-5 from a fold; 3, case (4) with certainty.
//
// METHOD. The half-hole is cut into about 15 pieces, each followed with its derivatives (engine.rs). A band is cut when a
// step cannot be decided. When the image of X* is too close to a fold to decide on which side it is, the program continues
// with the shorter half-hole [0,.75H].
//
// ERROR TERMS. engine.rs; curvatures certified by (C4).
//
// USAGE.  c7 table.bin hmax threads curvatures widths [key=value ...]
//         curvatures: file written by c4 with LIST=file; widths: ../c9c11/reduced_widths.txt.
//         keys: h (half-width of the other folds), t2=41, pr=3e-5, l0=1.2e-3, l2=4e-3, l4=4.4e-3, e4=1e-4, ez=1.1e-11,
//         d0=3e-4, dt=3.2e-4, fac=4001.2, dmax=5e-4, wm, ra; last=37 stops after step 37.
//         Environment: STEP, OFFSET, BAND, DBG, SLOW, TMAX (seconds per band), STEPS_FILE and UNDECIDED_FILE (files for the
//         passages of (3) and for the undecided bands). With DBG=1 the lines "end1" and "passage4" describe these passages.
// OUTPUT. "undecided 0" and one or two lines for each of the statements (1) to (6).
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
mod engine;
#[path = "../c9c11/fold_arc.rs"]
mod fold_arc;
mod follow;
use engine::*;
use fold_arc::sigb;
use follow::*;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
const NP: usize = 135;
const NS: usize = 22;
const G: f64 = 5e-4;
struct Q {
    t2: usize,
    pr: f64,
    sa: f64,
    l0: f64,
    l2: f64,
    l4: f64,
    e4: f64,
    ez: f64,
    d0: f64,
    dt: f64,
    factor: f64,
    nmax: usize,
    wm: f64,
    ra: f64,
    dbg: bool,
    dmax: f64,
    last: usize,
}
struct Mc {
    sa: f64,
    sb: f64,
    o: Vec<StepJ>,
}
/// D on the box; None: no fold at less than g from the box (|x|<=.12, |m|<=1/4, sigma in [.27,.46];
/// sigma varies by at most 1.24 per unit of x). (D, certainly in the window with a margin 2e-4)
fn d_box(mo: &Mo, o: &[StepJ], j: usize, g: f64, exact: bool) -> Option<(I, bool)> {
    let c = &mo.c;
    let p = &o[j];
    let m = if exact { p.mu } else { p.tau };
    // vertical tangent in the box: mu-tau=.3^j/(W^2 a) up to the sign, so the slope is large everywhere
    // if a is small
    if exact && !(m.w() < 9e9) {
        let mut b = 1f64;
        for _ in 0..j {
            b = dn(b * dn(0.3))
        }
        if dn(b / up(up(p.w.mag() * p.w.mag()) * p.a.v.mag())) - p.tau.mag() > 0.26 + 0.3 * g {
            return None;
        }
    }
    if p.x.mig() > 0.1201 + g || m.mig() > 0.2501 + 0.3 * g {
        return None;
    }
    let mut sg = mo.sig(o, j);
    if sg.map(|z| z.w() > 1e-6).unwrap_or(true) {
        if let Some(z) = sigb(mo, p.x, p.y) {
            sg = Some(match sg {
                Some(y) => match y.meet(z) {
                    Some(t) => t,
                    None => y,
                },
                None => z,
            })
        }
    }
    let f = iv(0.2699 - 1.3 * g, 0.4601 + 1.3 * g);
    let s = match sg {
        Some(z) => match z.meet(f) {
            Some(y) => y,
            None => return None,
        },
        None => f,
    };
    let su =
        sg.map(|z| z.lo >= 0.2702 && z.hi <= 0.4598).unwrap_or(false) && p.x.mag() <= 0.1198 && m.mag() <= 0.2498;
    Some(((m - c.b * s) / c.a28 - p.x, su))
}
#[derive(Clone, Copy)]
struct St {
    n2: usize,
    m2: f64,
    n4: usize,
    m4: usize,
    e4: f64,
    n5: usize,
    m5: f64,
    j1: usize,
    s1: usize,
    d1: f64,
    l3: usize,
    dv: f64,
    jl: usize,
    sp: usize,
    shortened: usize,
    n0: usize,
    q3: f64,
    q4: f64,
    qk: usize,
    qt: f64,
    z0: usize,
    zt: f64,
    p2: [usize; 130],
    h2: [f64; 130],
}
impl St {
    /// neutral element of merge
    fn new() -> St {
        St {
            n2: 0,
            m2: 9e9,
            n4: 0,
            m4: 999,
            e4: 0.,
            n5: 0,
            m5: 0.,
            j1: 999,
            s1: 0,
            d1: 9.,
            l3: 0,
            dv: 9.,
            jl: 999,
            sp: 0,
            shortened: 0,
            n0: 0,
            q3: 0.,
            q4: 0.,
            qk: 0,
            qt: 0.,
            z0: 0,
            zt: 0.,
            p2: [0; 130],
            h2: [0.; 130],
        }
    }
    /// joins the statistics of two sets of bands
    fn merge(&mut self, o: &St) {
        self.n2 += o.n2;
        self.m2 = self.m2.min(o.m2);
        self.n4 += o.n4;
        self.m4 = self.m4.min(o.m4);
        self.e4 = self.e4.max(o.e4);
        self.n5 += o.n5;
        self.m5 = self.m5.max(o.m5);
        self.j1 = self.j1.min(o.j1);
        self.s1 += o.s1;
        self.d1 = self.d1.min(o.d1);
        self.l3 += o.l3;
        self.dv = self.dv.min(o.dv);
        self.jl = self.jl.min(o.jl);
        self.sp += o.sp;
        self.shortened += o.shortened;
        self.n0 += o.n0;
        self.q3 = self.q3.max(o.q3);
        self.q4 = self.q4.max(o.q4);
        self.qk += o.qk;
        self.qt = self.qt.max(o.qt);
        self.z0 += o.z0;
        self.zt = self.zt.max(o.zt);
        for i in 0..130 {
            self.p2[i] += o.p2[i];
            self.h2[i] = self.h2[i].max(o.h2[i])
        }
    }
}
enum R {
    End(usize, u8),
    Split(u8, usize),
}
/// lines of the list, for the half-width H' of the fold c'
struct Li {
    v: Vec<[f64; 5]>,
} // x y m r+h H
impl Li {
    /// applies op to the lines of the list with abscissa in [a,b] that meet the curve y
    fn search<F: FnMut(f64, f64)>(&self, a: f64, b: f64, mut op: F, y: &dyn Fn(f64) -> I) {
        let i = self.v.partition_point(|z| z[0] < a);
        for z in self.v[i..].iter().take_while(|z| z[0] <= b) {
            let t = y(z[0]);
            if z[1] >= t.lo - z[3] && z[1] <= t.hi + z[3] {
                op(z[0], z[4])
            }
        }
    }
}
/// one band and one side: follows the pieces of the half-hole and checks (1) to (6) at each step
fn follow_side(
    mo: &Mo,
    q: &Q,
    li: &Li,
    b: &S,
    fe: &Fe,
    p0: I,
    sd: f64,
    hh: f64,
    tiny: bool,
    st: &mut St,
    l3: &mut Vec<(i8, usize, bool)>,
) -> R {
    let su = |a: f64, e: f64, n: usize| {
        let (x, y) = (sd * a, sd * e);
        let (x, y) = (x.min(y), x.max(y));
        let o = mo.follow_from(b, fe, Some(p0), x, y, n, false, 0.02);
        if o.len() > n || a < 2e-9 {
            o
        } else {
            follow_vectors(mo, b, fe, x, y, n, 0.02, o)
        }
    };
    let t = su(0., 0., NP);
    let (pd, pr) = (su(2e-8, 2e-8, NP), su(1e-11, 1e-11, NP));
    let mut bo = vec![hh, hh * 0.75, hh * 0.5];
    let mut e = hh * 0.5;
    while e * 0.70710678 > 3.3e-9 {
        e *= 0.70710678;
        bo.push(e)
    }
    for z in [3e-9, 1e-9, 1e-10, q.ez, 0.] {
        bo.push(z)
    }
    let mut ms: Vec<Mc> = bo.windows(2).map(|z| Mc { sa: z[1], sb: z[0], o: su(z[1], z[0], NP) }).collect();
    let hm = 0.5 * hh;
    let mut hx = hh;
    let mut arcs = [(3e-9, hh), (hm, hh), (3e-9, hm)];
    let mut last_close = [0usize; 3];
    let mut seen = [1usize; 3];
    let sr = q.ra * 1.10;
    let contains_fold = |ms: &Vec<Mc>, j: usize| -> bool {
        let mut stack: Vec<(f64, f64, usize, usize, f64)> =
            (0..ms.len()).filter(|&m| ms[m].sa >= q.ez).map(|m| (ms[m].sa, ms[m].sb, 0, m, 9e9)).collect();
        let mut nb = 0;
        let mut sg = 0f64;
        let mut gap = 0f64;
        while let Some((a, e, g, m, lp)) = stack.pop() {
            nb += 1;
            if nb > 900 {
                break;
            }
            let tmp;
            let o = if g == 0 {
                &ms[m].o
            } else {
                tmp = su(a, e, j + NS);
                &tmp
            };
            let mut l = 9f64;
            if j < o.len() {
                l = o[j].x.w();
                match d_box(mo, o, j, 0., true) {
                    None => {
                        sg = 0.;
                        gap = 0.;
                        continue;
                    }
                    Some((v, _)) if !(v.w() < 0.3) => {
                        if g > 24 {
                            sg = 0.;
                            gap = 0.;
                            continue;
                        }
                    }
                    Some((v, true)) => {
                        if v.mig() > 0. {
                            let z = v.lo.signum();
                            if sg == -z && gap < 1e-4 {
                                return true;
                            }
                            sg = z;
                            gap = 0.;
                            continue;
                        }
                        if (l < 1.5 * t[j].x.w() + 1e-9 || l > 0.75 * lp) {
                            gap += l;
                            continue;
                        }
                    }
                    Some((v, false)) => {
                        if v.mig() > 1e-3 || (l < 1.5 * t[j].x.w() + 1e-9 || l > 0.75 * lp) {
                            gap += l;
                            continue;
                        }
                    }
                }
            }
            if g > 24 {
                sg = 0.;
                gap = 0.;
                let _ = l;
                continue;
            }
            let c = 0.5 * (a + e);
            stack.push((c, e, g + 1, m, l));
            stack.push((a, c, g + 1, m, l));
        }
        false
    };
    for j in 2..=q.nmax {
        if j > q.last {
            return R::End(j, 1);
        }
        if j >= t.len() {
            return R::Split(1, j);
        }
        let p = &t[j];
        if p.x.w() > q.wm && !tiny {
            return R::Split(5, j);
        }
        let mut k = 0;
        while k < ms.len() {
            if j >= ms[k].o.len() && ms.len() < 400 && ms[k].sb - ms[k].sa > 1e-5 * hh {
                let (a, e) = (ms[k].sa, ms[k].sb);
                let c = 0.5 * (a + e);
                let (u, v) = (su(c, e, NP), su(a, c, NP));
                ms[k] = Mc { sa: c, sb: e, o: u };
                ms.insert(k + 1, Mc { sa: a, sb: c, o: v });
                continue;
            }
            k += 1
        }
        // the image of X* is too close to a fold to know on which side it is: we continue with the shorter
        // half-hole [0,.75H], which is also valid (q is beyond X*)
        let arc = |ms: &Vec<Mc>, j: usize, a: f64, e: f64, s: f64| -> bool {
            let mut stack: Vec<(f64, f64, usize, usize, f64)> = (0..ms.len())
                .filter(|&m| ms[m].sa >= a && ms[m].sb <= e)
                .map(|m| (ms[m].sa, ms[m].sb, 0, m, 9e9))
                .collect();
            let mut nb = 0;
            while let Some((a, e, g, m, lp)) = stack.pop() {
                nb += 1;
                let tmp;
                let o = if g == 0 {
                    &ms[m].o
                } else {
                    tmp = su(a, e, j + NS);
                    &tmp
                };
                if j < o.len()
                    && match d_box(mo, o, j, 0., a > 0.) {
                        None => true,
                        Some((d, _)) => d.mig() > s,
                    }
                {
                    continue;
                }
                let l = if j < o.len() { o[j].x.w() } else { 8e9 };
                if (l < 1.5 * t[j].x.w() + 0.1 * s || l > 0.75 * lp && l < 1.) && (a == 0. || e - a < 0.02 * a)
                    || nb > 400
                    || g > 40
                {
                    return false;
                }
                let c = 0.5 * (a + e);
                stack.push((a, c, g + 1, m, l));
                stack.push((c, e, g + 1, m, l));
            }
            true
        };
        let free = arc(&ms, j, 3e-9, hx, sr);
        let mut fold1 = false;
        if !free {
            fold1 = contains_fold(&ms, j);
            if !fold1 {
                if hx == hh && arc(&ms, j, 3e-9, 0.75 * hh, sr) {
                    hx = 0.75 * hh;
                    ms.retain(|m| m.sb <= hx);
                    arcs = [(3e-9, hx), (hm, hx), (3e-9, hm)];
                    st.shortened += 1;
                    st.j1 = st.j1.min(j)
                } else {
                    if q.dbg && tiny_dbg(b) {
                        let mut stack: Vec<(f64, f64)> = vec![(3e-9, hx)];
                        let mut k = 0;
                        while let Some((a, e)) = stack.pop() {
                            k += 1;
                            if k > 400 {
                                break;
                            }
                            let o = su(a, e, j + NS);
                            if j < o.len() {
                                let z = d_box(mo, &o, j, 0., true);
                                if match z {
                                    None => true,
                                    Some((d, _)) => d.mig() > sr,
                                } {
                                    continue;
                                }
                                if o[j].x.w() < 3. * t[j].x.w() + 1e-8 {
                                    println!(
                                        "ZERO step {j} s {a:.4e} {e:.4e} x {:.9} {:.9} m {:.6} \
{:.6} D {:?} sigma {:?} | tip x {:.9} w {:.1e}",
                                        o[j].x.lo,
                                        o[j].x.hi,
                                        o[j].mu.lo,
                                        o[j].mu.hi,
                                        z.map(|z| (z.0.lo, z.0.hi, z.1)),
                                        mo.sig(&o, j).map(|s| (s.lo, s.hi)),
                                        t[j].x.mid(),
                                        t[j].x.w()
                                    );
                                    continue;
                                }
                            } else {
                                println!("SHORT step {j} s {a:.4e} {e:.4e} length {}", o.len());
                                if e - a < 1e-14 {
                                    continue;
                                }
                            }
                            let c = 0.5 * (a + e);
                            stack.push((a, c));
                            stack.push((c, e))
                        }
                    }
                    return R::Split(4, j);
                }
            }
        }
        let lg = |a: f64, e: f64| -> I {
            let mut z = pt(0.);
            for m in &ms {
                if m.sa >= a && m.sb <= e {
                    z = z + if j >= m.o.len() { iv(0., 9.) } else { m.o[j].dx.abs() * (pt(m.sb) - pt(m.sa)) }
                }
            }
            z
        };
        let (e10, e3, la) = (lg(0., q.ez), lg(0., 3e-9), lg(3e-9, hx));
        let length = e3 + la;
        // (6): a point of the half-hole is at a passage (true slope, |D|<=d0): the tip is there too, |D|<=dt
        // (slope of the prolongation)
        if j >= 22 {
            let mut ok0 = |o: &[StepJ]| -> bool {
                if j >= o.len() {
                    return false;
                }
                match d_box(mo, o, j, 0., true) {
                    None => true,
                    Some((d, _)) if d.mig() > q.d0 || o[j].x.mig() > 0.0935 || o[j].mu.mig() > 0.1715 => true,
                    _ => match d_box(mo, &t, j, G, false) {
                        Some((e, _)) if e.mag() <= q.dt => {
                            st.z0 += 1;
                            st.zt = st.zt.max(e.mag());
                            true
                        }
                        _ => false,
                    },
                }
            };
            if !ok0(if j <= 31 { &pd } else { &pr }) {
                return R::Split(10, j);
            }
            if j >= 32 && j <= 37 {
                let mut stack = vec![(1e-11f64, 2e-8f64)];
                let mut nb = 0;
                while let Some((a, e)) = stack.pop() {
                    nb += 1;
                    let o = su(a, e, j + NS);
                    if ok0(&o) {
                        continue;
                    }
                    if nb > 400 || e - a < 0.02 * a {
                        return R::Split(10, j);
                    }
                    let c = (a * e).sqrt();
                    stack.push((a, c));
                    stack.push((c, e))
                }
            }
        }
        // (5); 1.05: length against abscissa, slope <=.3
        // also examined if the healthy point z0 of the half-hole (s=2e-8 up to step 37, 1e-11 afterwards)
        // can be at |x|<=.0935, slope <=.1715
        let z0_near = j >= 22 && {
            let o = if j <= 37 { &pd } else { &pr };
            if j >= o.len() {
                return R::Split(10, j);
            }
            o[j].x.mig() <= 0.0935 && o[j].mu.mig() <= 0.1715
        };
        if z0_near && (length - e10).lo <= 4.6e-4 && !(p.tau.mag() <= 0.3) {
            return R::Split(10, j);
        }
        if j >= 22 && (z0_near || p.x.mig() <= 0.13 && p.tau.mig() <= 0.3) && (length - e10).lo <= 4.6e-4 {
            let z = up(1.05 * e10.hi) / length.lo;
            if !(z <= 0.01) {
                return R::Split(9, j);
            }
            st.n5 += 1;
            st.m5 = st.m5.max(z)
        }
        // examination of the arc [a,e]: (nothing at less than s from a fold, certainly a fold inside)
        let mut last_near = |k: usize, jm: usize| {
            let i0 = (j + 1).saturating_sub(q.t2).max(2).max(seen[k] + 1);
            for i in (i0..=jm).rev() {
                if !arc(&ms, i, arcs[k].0, arcs[k].1, q.pr * 1.10) {
                    last_close[k] = last_close[k].max(i);
                    break;
                }
            }
            seen[k] = seen[k].max(jm);
            last_close[k]
        };
        // a possible fold in the image of A, or at less than 2e-9?
        if fold1 {
            st.j1 = st.j1.min(j);
            if !arc(&ms, j, 0., q.ez, 0.) {
                if length.lo < q.l0 {
                    return R::Split(3, j);
                }
            } else {
                if !arc(&ms, j, q.ez, 1e-9, 0.) {
                    st.s1 += 1
                }
                if let Some((d, _)) = d_box(mo, &t, j, G, false) {
                    st.d1 = st.d1.min(d.mig())
                }
                if q.dbg {
                    println!("end1 {:e} {:e} {sd} {j}", b.x.h, b.y.h)
                }
                return R::End(j, 1);
            }
        }
        let mut f3 = false;
        let mut near = false;
        if let Some((d, certain_all)) = d_box(mo, &t, j, G, false) {
            if p.w.mig() == 0. {
                return R::Split(2, j);
            }
            let dir = if p.w.hi < 0. { 1. } else { -1. };
            let r = d * pt(dir);
            // a possible fold in the image of [0,3e-9] or beyond the tip: zero of D at r (signed) from the tip
            // 1.10: any healthy points, curvature <=1/4; 1.067 below: on the line of c', at less than 5.2e-4
            // (curvature <=0.113)
            near = r.lo <= up(1.10 * e3.hi);
            if near && r.hi >= -3.85e-4 {
                let inside = r.hi >= 0.;
                if inside {
                    st.j1 = st.j1.min(j);
                    if r.lo > up(1.10 * e10.hi) {
                        return if contains_fold(&ms, j) {
                            st.s1 += 1;
                            st.d1 = st.d1.min(r.lo);
                            R::End(j, 1)
                        } else {
                            R::Split(6, j)
                        };
                    }
                }
                if length.lo < q.l0 {
                    if inside {
                        return R::Split(3, j);
                    }
                    if j < q.t2 {
                        st.jl = st.jl.min(j)
                    }
                    l3.push((sd as i8, j, hx < hh));
                    st.l3 += 1;
                    st.dv = st.dv.min(-r.hi);
                    if j > 31 {
                        st.q3 = st.q3.max(e10.hi)
                    }
                }
                if length.hi >= q.l0 {
                    let ok = j >= q.t2
                        && {
                            let z = last_near(0, j - 1);
                            st.m4 = st.m4.min(j - z);
                            z + q.t2 <= j
                        }
                        && (la.lo > q.l4 || up(1.05 * e3.hi) <= q.e4);
                    if !ok {
                        return R::Split(8, j);
                    }
                    let pz = su(3e-9, 3e-9, j + NS);
                    let dp = if j < pz.len() { d_box(mo, &pz, j, 0., true) } else { None };
                    match dp {
                        Some((v, true)) if v.mag() <= q.dmax && (v * pt(dir)).hi < 0. => st.q4 = st.q4.max(v.mag()),
                        _ => {
                            if la.lo <= q.l4 {
                                return R::Split(8, j);
                            } else {
                                st.qk += 1
                            }
                        }
                    }
                    st.qt = st.qt.max(e3.hi);
                    st.n4 += 1;
                    if q.dbg {
                        println!("passage4 {:e} {:e} {sd} {j}", b.x.h, b.y.h)
                    }
                    if inside {
                        st.sp += 1
                    }
                    if la.lo <= q.l4 {
                        st.e4 = st.e4.max(e3.hi)
                    }
                    f3 = certain_all && !inside && r.lo >= -3.36e-4 && length.lo >= q.l0;
                }
            }
        }
        // (2): fold on the side of X*, outside the half-hole (otherwise end 1 above). The start is a healthy
        // point z0 of the half-hole (s=2e-8 up to step 37, 1e-11 afterwards): from z0 to c' the leaf is
        // healthy and not recent, so dD/dx is in [-1.067,-.933]
        if j >= 22 {
            let pe = if j <= 37 { &pd } else { &pr };
            if j >= pe.len() {
                return R::Split(10, j);
            }
            if let Some((d, _)) = d_box(mo, pe, j, G, true) {
                if p.w.mig() == 0. {
                    return R::Split(2, j);
                }
                let dir = if p.w.hi < 0. { 1. } else { -1. };
                let r = d * pt(dir);
                if r.hi > 0. && r.lo <= 4.9e-4 && !near {
                    let e = &pe[j];
                    let s = if dir > 0. { 1. } else { -1. };
                    let (a, z) = if s > 0. {
                        (dn(e.x.lo + r.lo.max(0.) / 1.0671), up(e.x.hi + r.hi / 0.9329))
                    } else {
                        (dn(e.x.lo - r.hi / 0.9329), up(e.x.hi - r.lo.max(0.) / 1.0671))
                    };
                    let (xt, ye, xe, me) = (p.x, e.y, e.x, e.mu);
                    let mut worst = 9e9f64;
                    let mut which = (0., 0., 0.);
                    li.search(
                        a - 2e-8,
                        z + 2e-8,
                        |x, h| {
                            let dx = (pt(x) - xt).mig() - 2e-8;
                            let v = dn(dx - up(1.05 * e10.hi)) / up(h);
                            if v < worst {
                                worst = v;
                                which = (x, h, dx)
                            }
                        },
                        &|x| {
                            let u = pt(x) - xe;
                            ye + me * u + sym(up(0.14 * u.mag() * u.mag()) + 2e-8)
                        },
                    );
                    if worst >= 9e9 {
                        st.n0 += 1
                    } else {
                        if worst < q.factor {
                            if q.dbg {
                                println!(
                                    "(2) step {j} x {:e} y {:e} H {hh:.4e} tip {:.10} D \
{:.6e} fold x' {:.12} H' {:.5e} distance {:.6e} ratio \
{worst:.1}",
                                    b.x.h,
                                    b.y.h,
                                    xt.mid(),
                                    d.mid(),
                                    which.0,
                                    which.1,
                                    which.2
                                )
                            }
                            return R::Split(7, j);
                        }
                        st.n2 += 1;
                        st.m2 = st.m2.min(worst);
                        st.p2[j] += 1;
                        if length.hi > st.h2[j] {
                            st.h2[j] = length.hi
                        }
                    }
                }
            }
        }
        if f3 {
            return R::End(j, 3);
        }
        if j >= q.t2 {
            for k in 0..3 {
                if lg(arcs[k].0, arcs[k].1).lo >= q.l2 && last_near(k, j) + q.t2 <= j {
                    return R::End(j, 2);
                }
            }
        }
    }
    R::End(999, 0)
}
/// true for a band so thin that it is printed as a slow case
fn tiny_dbg(b: &S) -> bool {
    b.h < 2e-17
}
/// list of the bands, computation on both sides, output
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let mut q = Q {
        t2: 41,
        pr: 3e-5,
        sa: 3e-9,
        l0: 1.2e-3,
        l2: 4e-3,
        l4: 4.4e-3,
        e4: 1e-4,
        ez: 1.1e-11,
        d0: 3.0e-4,
        dt: 3.2e-4,
        factor: 4001.2,
        nmax: 125,
        wm: 1e-4,
        ra: 2e-9,
        dbg: std::env::var("DBG").is_ok(),
        dmax: 5.0e-4,
        last: usize::MAX,
    };
    let mut h0 = 1.065e-7;
    for m in a.iter().skip(6) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "h" => h0 = v,
            "t2" => q.t2 = v as usize,
            "pr" => q.pr = v,
            "l0" => q.l0 = v,
            "l2" => q.l2 = v,
            "l4" => q.l4 = v,
            "e4" => q.e4 = v,
            "ez" => q.ez = v,
            "d0" => q.d0 = v,
            "dt" => q.dt = v,
            "fac" => q.factor = v,
            "wm" => q.wm = v,
            "ra" => q.ra = v,
            "dmax" => q.dmax = v,
            "last" => q.last = v as usize,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
    let _ = q.sa;
    let reduced: Vec<[f64; 3]> = std::fs::read_to_string(&a[5])
        .unwrap()
        .lines()
        .map(|l| {
            let v: Vec<f64> = l.split_whitespace().map(|z| z.parse().unwrap()).collect();
            [v[0], v[1], v[2]]
        })
        .collect();
    let width = |x: f64, y: f64| {
        let mut h = h0;
        for r in &reduced {
            if (r[0] - x).abs() < 1e-6 && (r[1] - y).abs() < 1e-6 {
                h = h.min(r[2])
            }
        }
        h
    };
    let cb = Cb::read_table(&a[4]);
    let c = consts();
    let mo = Mo { t: &t, c };
    let td = std::time::Instant::now();
    let l = cover_folds(&mo, hm, nf);
    println!("{} bands, {} undecided, time {:.1} s", l.0.len(), l.2, td.elapsed().as_secs_f64());
    let bs = l.0;
    let li = Li {
        v: bs
            .iter()
            .map(|z| {
                let b = &z.0;
                [b.x.h, b.y.h, b.m, up(b.r + b.h), width(b.x.h, b.y.h)]
            })
            .collect(),
    };
    let ev = |k: &str, d: usize| std::env::var(k).map(|s| s.parse().unwrap()).unwrap_or(d);
    let (step, dec) = (ev("STEP", 1), ev("OFFSET", 0));
    let bd = std::env::var("BAND").ok().map(|s| s.parse::<f64>().unwrap());
    let dbg = std::env::var("DBG").is_ok();
    let nx = AtomicUsize::new(0);
    let tmax: f64 = std::env::var("TMAX").map(|s| s.parse().unwrap()).unwrap_or(1e9);
    let slow = std::env::var("SLOW").is_ok();
    let out: Mutex<(
        St,
        Vec<(f64, f64, f64, f64, usize, u8)>,
        [[usize; 4]; 130],
        usize,
        [usize; 11],
        Vec<(usize, i8, usize, bool)>,
    )> = Mutex::new((St::new(), vec![], [[0; 4]; 130], 0, [0; 11], vec![]));
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| loop {
                let i = dec + step * nx.fetch_add(1, Relaxed);
                if i >= bs.len() {
                    break;
                }
                let b0 = bs[i].0;
                if let Some(v) = bd {
                    if (b0.x.h - v).abs() > 2e-10 {
                        continue;
                    }
                }
                let hh = width(b0.x.h, b0.y.h);
                let tb = std::time::Instant::now();
                let mut st = St::new();
                let mut ec = vec![];
                let mut fi = vec![];
                let mut l3 = vec![];
                let mut reasons = [0usize; 11];
                let mut n = 0;
                let mut p: Vec<(S, u8)> = vec![(b0, 3)];
                let kb = match cb.k(&b0) {
                    Some(k) => k,
                    None => {
                        out.lock().unwrap().1.push((b0.x.h, b0.y.h, b0.h, b0.r, 0, 99));
                        continue;
                    }
                };
                while let Some((mut b, sides_left)) = p.pop() {
                    n += 1;
                    if tb.elapsed().as_secs_f64() > tmax {
                        ec.push((
                            b.x.h,
                            b.y.h,
                            b.h,
                            b.r,
                            reasons.iter().enumerate().max_by_key(|z| z.1).unwrap().0,
                            95,
                        ));
                        break;
                    }
                    let (mut fe, sg) = match mo.tighten(&mut b) {
                        Ok(Some(z)) => z,
                        Ok(None) => continue,
                        Err(_) => {
                            reasons[0] += 1;
                            if b.h < 1e-29 || n > 400000 {
                                ec.push((b.x.h, b.y.h, b.h, b.r, 0, 98));
                                break;
                            }
                            p.extend(
                                if b.r > 5e3 * b.h + 1e-13 { split_length(&b) } else { split_height(&b) }
                                    .iter()
                                    .map(|z| (*z, sides_left)),
                            );
                            continue;
                        }
                    };
                    match fe.m.meet(mo.c.a28 * (b.x.i() + sym(b.r)) + mo.c.b * sg) {
                        Some(m) => fe.m = m,
                        None => continue,
                    }
                    fe.k = kb;
                    fe.k1 = sym(0.25);
                    for (bit, sd) in [(1u8, 1f64), (2, -1.)] {
                        if sides_left & bit == 0 {
                            continue;
                        }
                        let tiny = b.h < 3e-28;
                        match follow_side(&mo, &q, &li, &b, &fe, mo.c.b * sg, sd, hh, tiny, &mut st, &mut l3) {
                            R::End(j, m) => {
                                if m == 0 {
                                    ec.push((b.x.h, b.y.h, b.h, b.r, j, 97))
                                } else {
                                    fi.push((j, m))
                                }
                            }
                            R::Split(m, j) => {
                                reasons[m as usize] += 1;
                                if dbg {
                                    println!(
                                        "split {m} step {j} x {:e} y {:e} h {:.1e} r {:.1e} side {sd}",
                                        b.x.h, b.y.h, b.h, b.r
                                    )
                                }
                                if tiny || n > 400000 {
                                    ec.push((b.x.h, b.y.h, b.h, b.r, j, m));
                                    continue;
                                }
                                let v = if b.r > 1e6 * b.h + 1e-13 { split_length(&b) } else { split_height(&b) };
                                p.extend(v.iter().map(|z| (*z, bit)))
                            }
                        }
                    }
                    if n > 400000 {
                        ec.push((b0.x.h, b0.y.h, b0.h, b0.r, 0, 96));
                        break;
                    }
                }
                if slow && tb.elapsed().as_secs_f64() > 0.5 {
                    println!(
                        "SLOW time {:.1} s x {:e} y {:e} n {n} reasons \
{reasons:?} ec {:?}",
                        tb.elapsed().as_secs_f64(),
                        b0.x.h,
                        b0.y.h,
                        ec.first()
                    )
                }
                let mut o = out.lock().unwrap();
                o.0.merge(&st);
                o.1.extend(ec);
                for (j, m) in fi {
                    o.2[j][m as usize] += 1
                }
                o.3 += n;
                l3.sort();
                l3.dedup();
                o.5.extend(l3.iter().map(|z| (i, z.0, z.1, z.2)));
                for k in 0..11 {
                    o.4[k] += reasons[k]
                }
            });
        }
    });
    let (s, e, f, n, reasons, l3) = out.into_inner().unwrap();
    println!(
        "(C7): {} bands, {n} after further cuts, reasons \
{reasons:?}, undecided {}; time {:.1} s",
        bs.len() / step,
        e.len(),
        td.elapsed().as_secs_f64()
    );
    for z in e.iter().take(12) {
        println!("   {z:?}")
    }
    if let Ok(f) = std::env::var("STEPS_FILE") {
        let mut w = String::new();
        for z in &l3 {
            w += &format!("{} {} {} {}\n", z.0, z.1, z.2, z.3 as u8)
        }
        std::fs::write(f, w).unwrap()
    }
    if let Ok(f) = std::env::var("UNDECIDED_FILE") {
        let mut w = String::new();
        for z in &e {
            w += &format!("{:e} {:e} {:e} {:e} {} {}\n", z.0, z.1, z.2, z.3, z.4, z.5)
        }
        std::fs::write(f, w).unwrap()
    }
    println!(
        "ends: steps {:?} to {:?}; end 1: {}, end 2: {}, end 3: {}",
        (0..130).find(|&j| f[j] != [0; 4]),
        (0..130).rev().find(|&j| f[j] != [0; 4]),
        f.iter().map(|z| z[1]).sum::<usize>(),
        f.iter().map(|z| z[2]).sum::<usize>(),
        f.iter().map(|z| z[3]).sum::<usize>()
    );
    println!(
        "(1) first possible fold in the half-hole: step {}; \
fold at >= {:.3e} (|D|) from the tip; folds possibly \
before the image of the point 1e-9: {}",
        s.j1, s.d1, s.s1
    );
    println!(
        "(2) {} passages with a fold outside the half-hole, on \
the side of X*: distance/H' >= {:.1}; and {} where no \
line fits",
        s.n2, s.m2, s.n0
    );
    println!(
        "(3) {} passages beyond the tip with l<1.2e-3 (list of \
(C5)), tip at >= {:.3e}, first step <41: {}",
        s.l3, s.dv, s.jl
    );
    println!(
        "(4) {} passages with l>=1.2e-3 ({} of them where the \
fold can be in the end zone): at least {} steps since \
the last passage at <3e-5; point 3e-9 at <= {:.2e} from \
the tip when l(A)<=4.4e-3",
        s.n4, s.sp, s.m4, s.e4
    );
    println!(
        "after step 31, image of the end zone in (3) <= {:.2e}; \
in (4), |D| at the point 3e-9 <= {:.3e}, and a passage \
is certain there, except in {} cases with l(A)>4.4e-3; \
point 3e-9 at <= {:.2e} from the tip",
        s.q3, s.q4, s.qk, s.qt
    );
    println!("X* almost on a fold: {} pieces continued with 0.75 H", s.shortened);
    println!(
        "(2) by step (step, passages, longest half-hole): {:?}",
        (0..130).filter(|&i| s.p2[i] > 0).map(|i| (i, s.p2[i], s.h2[i])).collect::<Vec<_>>()
    );
    println!(
        "(6) {} cases where a point of the half-hole can be at \
a passage: |D| at the tip <= {:.4e}",
        s.z0, s.zt
    );
    println!("(5) {} cases, end zone <= {:.3e} of the half-hole", s.n5, s.m5);
}
