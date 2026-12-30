// Fact (C5): complete list of the pairs (band, step) for which a leaf stops at a tip just before a fold.
//
// STATEMENT. For each band, each side and each step: if a virtual fold can be at distance <3.85e-4 beyond the tip
// while the image of the half-hole [c,X*], |c-X*|=H, can be shorter than 1.2e-3, the pair is in the list. The program
// also bounds from below the distance from the tip, and from the image of X*, to the virtual fold.
// With young=9.5e-4, first part of (C5)(4): the list contains every pair (band, step), 22<=step<=37, at which the tip
// can be at a passage with |D|<=9.5e-4, for both signs of D and any length of the half-hole.
//
// METHOD. For each band and each side the images of the tip and of the half-hole are followed until a certain end:
//   end 1: a fold is certainly in the image of the half-hole;
//   end 2: the image of one of the arcs [3e-9,H], [H/2,H], [3e-9,H/2] has length >=4e-3, at least 41 steps after the
//          start and after the last possible passage of this arc at <3e-5 from a fold;
//   end 3: the fold is at <3.6e-4 beyond the tip and the half-hole is longer than 1.2e-3.
// A band that is too thick to conclude is cut again. Unless NO_VIRTUAL is set, the prolonged lines are followed in the
// same way on both sides ("prolonged lines" in the output), and each pair is searched in the list of virtual_folds.rs.
//
// ERROR TERMS. engine.rs. The curvature of each band is the one certified by (C4) (argument "curvatures").
//
// USAGE.  c5 table.bin hmax threads curvatures output [key=value ...]
//         curvatures: file written by c4 with LIST=file. Environment: WIDTHS=file "x y H" of the folds with a smaller
//         half-width; STEP, OFFSET, BAND, DBG, SLOW, TMAX (time limit for one band, in seconds).
//         young=9.5e-4: only the tip is followed, up to step 37.
// OUTPUT. "undecided 0". The file has one line per piece: id, x (2 parts), y (2 parts), slope, r, h, slope interval,
// curvature interval, side, step, distance tip-fold, length of the half-hole, W, distance X*-fold, H.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
mod engine;
#[path = "../c9c11/fold_arc.rs"]
mod fold_arc;
#[path = "../c9c11/virtual_folds.rs"]
mod virtual_folds;
use engine::*;
use fold_arc::sigb;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
const NP: usize = 135;
const NS: usize = 22;
#[derive(Clone, Copy)]
struct Q {
    h: f64,
    dist: f64,
    ell: f64,
    l2: f64,
    t2: usize,
    pr: f64,
    nmax: usize,
    wm: f64,
    wp: f64,
    young: f64,
}
struct Mc {
    sa: f64,
    sb: f64,
    o: Vec<StepJ>,
}
/// D on the box at step j; None: a passage is impossible.  (D, true if certainly |x|<=.12,
/// |slope|<=1/4 and sigma in the window)
fn dj(mo: &Mo, o: &[StepJ], j: usize) -> Option<(I, bool)> {
    let c = &mo.c;
    let p = &o[j];
    if p.x.mig() > 0.1205 || p.tau.mig() > 0.2515 {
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
    if let Some(z) = sg {
        if ordinary(z) {
            return None;
        }
    }
    let su = sg.map(surely_fold).unwrap_or(false) && p.x.mag() <= 0.12 && p.tau.mag() <= 0.25;
    let s = match sg {
        Some(z) => z.meet(iv(0.27, 0.46)).unwrap_or(z),
        None => iv(0.27, 0.46),
    };
    Some(((p.tau - c.b * s) / c.a28 - p.x, su))
}
pub struct Co {
    pub id: usize,
    pub b: S,
    pub fe: Fe,
    pub j: usize,
    pub sd: f64,
    pub r: I,
    pub l: I,
    pub w: I,
    pub xs: I,
    pub h: f64,
}
enum R {
    End(usize, u8, Vec<(usize, I, I, I, I)>, f64),
    Split(u8, usize),
}
/// Continues a computation that Mo::follow has interrupted at step j0 because the image of the leaf
/// becomes vertical: same orbits, vectors instead of slopes.
/// F^j(q)-F^j(centre) = V_j (s-sm+rho) + U_j beta: to move the fold by rho along the band is to move
/// s by rho, up to the difference of the slopes.
/// V, U: images of d/ds and of (1,0) (time 1); beta: horizontal uncertainty at time 1.
fn follow_vectors(mo: &Mo, b: &S, fe: &Fe, sa: f64, sb: f64, n: usize, lmax: f64, mut o: Vec<StepJ>) -> Vec<StepJ> {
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
/// [c,X*] cut into pieces [sa,sb] (ends H 2^(-i/2), H/2 included, then 3e-9 and 0); lengths by
/// integration of dx/ds, so without the common uncertainty of the tip
fn follow_side(mo: &Mo, q: &Q, b: &S, fe: &Fe, sd: f64, hh: f64, tiny: bool) -> R {
    let su = |a: f64, e: f64, n: usize| {
        let (x, y) = (sd * a, sd * e);
        let (x, y) = (x.min(y), x.max(y));
        let o = mo.follow(b, fe, x, y, n, false, 0.02);
        if o.len() > n || a < 2e-9 {
            o
        } else {
            follow_vectors(mo, b, fe, x, y, n, 0.02, o)
        }
    };
    let t = su(0., 0., NP);
    let mut bo = vec![hh, hh * 0.75, hh * 0.5];
    let mut e = hh * 0.5;
    while e * 0.70710678 > 3.3e-9 {
        e *= 0.70710678;
        bo.push(e)
    }
    bo.push(3e-9);
    bo.push(0.);
    let mut ms: Vec<Mc> = bo.windows(2).map(|z| Mc { sa: z[1], sb: z[0], o: su(z[1], z[0], NP) }).collect();
    let hm = 0.5 * hh;
    let arcs = [(3e-9, hh), (hm, hh), (3e-9, hm)];
    // last possible close passage, and last step examined, for each arc
    let mut l = vec![];
    let mut rp = 9f64;
    let mut pres = [0usize; 3];
    let mut seen = [0usize; 3];
    for j in 2..=q.nmax {
        if j >= t.len() {
            return R::Split(1, j);
        }
        let p = &t[j];
        if p.x.w() > q.wm && !tiny {
            return R::Split(5, j);
        }
        // a piece that has become too long to be followed is cut again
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
        let lg = |k: usize| -> I {
            let m = &ms[k];
            if j >= m.o.len() {
                return iv(0., 9.);
            }
            m.o[j].dx.abs() * (pt(m.sb) - pt(m.sa))
        };
        let mut length = pt(0.);
        for k in 0..ms.len() {
            length = length + lg(k)
        }
        // is there certainly a fold in the image of the half-hole at step j?  D changes its sign there
        // between two points joined by pieces in the window of the passages
        let contains_fold = |j: usize| -> bool {
            let mut stack: Vec<(f64, f64, usize, usize)> =
                (0..ms.len()).map(|m| (ms[m].sa, ms[m].sb, 0, m)).collect();
            let mut nb = 0;
            let mut sg = 0f64;
            while let Some((a, e, g, m)) = stack.pop() {
                nb += 1;
                if nb > 600 {
                    break;
                }
                let tmp;
                let o = if g == 0 {
                    &ms[m].o
                } else {
                    tmp = su(a, e, j + NS);
                    &tmp
                };
                if j < o.len() {
                    match dj(mo, o, j) {
                        None => {
                            sg = 0.;
                            continue;
                        }
                        Some((v, true)) => {
                            if v.mig() > 0. {
                                let z = v.lo.signum();
                                if sg == -z {
                                    return true;
                                }
                                sg = z;
                                continue;
                            }
                            if o[j].x.w() < 1.5 * t[j].x.w() + 1e-6 {
                                continue;
                            }
                        }
                        _ => {}
                    }
                }
                if g > 14 {
                    sg = 0.;
                    continue;
                }
                let c = 0.5 * (a + e);
                stack.push((c, e, g + 1, m));
                stack.push((a, c, g + 1, m));
            }
            false
        };
        if let Some((d, _)) = dj(mo, &t, j) {
            // direction of the half-hole: sign of W a', a'<0
            if p.w.mig() == 0. {
                return R::Split(2, j);
            }
            let dir = if p.w.hi < 0. { 1. } else { -1. };
            let r = d * pt(dir);
            if r.lo < 0. && r.mig() <= q.dist && length.lo < q.ell {
                if r.hi >= 0. && !tiny {
                    return R::Split(3, j);
                }
                let xs = length - r;
                if r.w() > (0.02 * r.mig()).max(1e-10) && !tiny {
                    return R::Split(4, j);
                }
                l.push((j, r, length, p.w, xs));
            }
            // end 1: D changes its sign along the half-hole, and the pieces up to there are in the window
            if r.lo > 0. && length.lo < q.ell {
                rp = rp.min(r.lo)
            }
            if r.lo > 0. && length.hi >= r.lo && contains_fold(j) {
                return R::End(j, 1, l, rp);
            }
        }
        // end 2; and end 3: fold at less than 3.6e-4 beyond the tip, half-hole >=1.2e-3
        let f3 = length.lo >= q.ell
            && match dj(mo, &t, j) {
                Some((d, true)) => {
                    let r = d * pt(if p.w.hi < 0. { 1. } else { -1. });
                    p.w.mig() > 0. && r.hi < 0. && r.lo >= -3.36e-4
                }
                _ => false,
            };
        if j >= q.t2 {
            for (k, (aa, bb)) in arcs.iter().enumerate() {
                let inside = |m: &Mc| m.sa >= *aa && m.sb <= *bb;
                let mut la = 0f64;
                for i in 0..ms.len() {
                    if inside(&ms[i]) {
                        la = dn(la + lg(i).lo)
                    }
                }
                if la < q.l2 && !(f3 && k == 0) {
                    continue;
                }
                // could the arc pass at <3e-5 from a fold at step i?  from the most recent step to the oldest
                // one
                let i0 = (j + 1 - q.t2).max(2).max(seen[k] + 1);
                for i in (i0..=j).rev() {
                    let mut stack: Vec<(f64, f64, usize, usize)> =
                        (0..ms.len()).filter(|m| inside(&ms[*m])).map(|m| (ms[m].sa, ms[m].sb, 0, m)).collect();
                    let mut nb = 0;
                    let mut pr = false;
                    while let Some((a, e, g, m)) = stack.pop() {
                        nb += 1;
                        let tmp;
                        let o = if g == 0 {
                            &ms[m].o
                        } else {
                            tmp = su(a, e, i + NS);
                            &tmp
                        };
                        let far = i < o.len()
                            && match dj(mo, o, i) {
                                None => true,
                                Some((d, _)) => d.mig() > q.pr * 1.07,
                            };
                        if far {
                            continue;
                        }
                        if i < o.len() && o[i].x.w() < 1.5 * t[i].x.w() + 5e-6 || nb > 400 || g > 30 {
                            if t[i].x.w() > q.wp && !tiny {
                                if i == j && contains_fold(j) {
                                    return R::End(j, 1, l, rp);
                                }
                                return R::Split(6, j);
                            }
                            pr = true;
                            break;
                        }
                        let c = 0.5 * (a + e);
                        stack.push((a, c, g + 1, m));
                        stack.push((c, e, g + 1, m));
                    }
                    if pr {
                        if i == j && contains_fold(j) {
                            return R::End(j, 1, l, rp);
                        }
                        pres[k] = pres[k].max(i);
                        break;
                    }
                }
                seen[k] = j;
                if j >= pres[k] + q.t2 {
                    return R::End(j, if la < q.l2 { 3 } else { 2 }, l, rp);
                }
            }
        }
    }
    R::End(999, 0, l, rp)
}
/// curvatures certified by (C4) (../c4c6/c4.rs, LIST): y''(c) of each band; fitted |y'''| <=.245 and
/// rest <=K2 for all of them
struct Cb {
    v: Vec<[f64; 4]>,
}
impl Cb {
    /// reads x, y and the interval of curvature of each band
    fn read_table(f: &str) -> Cb {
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
    fn k(&self, b: &S) -> Option<I> {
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
/// (C5)(4), key young: every tip that can be at a passage with |D|<=young, on either side of the
/// fold, at the steps 22 to 37
fn young_tips(mo: &Mo, q: &Q, b: &S, fe: &Fe, tiny: bool) -> R {
    let t = mo.follow(b, fe, 0., 0., 65, false, 0.02);
    let mut l = vec![];
    for j in 2..=37 {
        if j >= t.len() {
            return R::Split(1, j);
        }
        let p = &t[j];
        if p.x.w() > q.wm && !tiny {
            return R::Split(5, j);
        }
        if j < 22 {
            continue;
        }
        if let Some((d, _)) = dj(mo, &t, j) {
            if p.w.mig() == 0. {
                return R::Split(2, j);
            }
            let dir = if p.w.hi < 0. { 1. } else { -1. };
            let r = d * pt(dir);
            if r.mig() > q.young {
                continue;
            }
            if r.w() > (0.02 * r.mig()).max(1e-10) && !tiny {
                return R::Split(4, j);
            }
            l.push((j, r, pt(0.), p.w, r));
        }
    }
    R::End(37, 1, l, 9.)
}
/// list of the bands, computation on both sides, prolonged lines, output
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let mut q = Q {
        h: 1.065e-7,
        dist: 3.85e-4,
        ell: 1.2e-3,
        l2: 4e-3,
        t2: 41,
        pr: 3e-5,
        nmax: 120,
        wm: 1e-4,
        wp: 4e-6,
        young: 0.,
    };
    for m in a.iter().skip(6) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "h" => q.h = v,
            "dist" => q.dist = v,
            "ell" => q.ell = v,
            "l2" => q.l2 = v,
            "t2" => q.t2 = v as usize,
            "pr" => q.pr = v,
            "nmax" => q.nmax = v as usize,
            "wm" => q.wm = v,
            "wp" => q.wp = v,
            "young" => q.young = v,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
    let young = q.young > 0.;
    let reduced: Vec<(f64, f64, f64)> = std::env::var("WIDTHS")
        .map(|f| {
            std::fs::read_to_string(f)
                .unwrap()
                .lines()
                .map(|l| {
                    let v: Vec<f64> = l.split_whitespace().map(|z| z.parse().unwrap()).collect();
                    (v[0], v[1], v[2])
                })
                .collect()
        })
        .unwrap_or(vec![]);
    let cb = Cb::read_table(&a[4]);
    let c = consts();
    let mo = Mo { t: &t, c };
    let td = std::time::Instant::now();
    let l = cover_folds(&mo, hm, nf);
    println!("{} bands, {} undecided, time {:.1} s", l.0.len(), l.2, td.elapsed().as_secs_f64());
    let bs = l.0;
    let step: usize = std::env::var("STEP").map(|s| s.parse().unwrap()).unwrap_or(1);
    let dec: usize = std::env::var("OFFSET").map(|s| s.parse().unwrap()).unwrap_or(0);
    let bd = std::env::var("BAND").ok().map(|s| s.parse::<f64>().unwrap());
    let dbg = std::env::var("DBG").is_ok();
    let virt = std::env::var("NO_VIRTUAL").is_err() && !young;
    let vt: Mutex<(usize, Vec<(usize, usize, f64)>, [usize; 4], f64, f64)> =
        Mutex::new((0, vec![], [0; 4], 9., 9.));
    let tmax: f64 = std::env::var("TMAX").map(|s| s.parse().unwrap()).unwrap_or(1e9);
    let slow = std::env::var("SLOW").is_ok();
    let nx = AtomicUsize::new(0);
    let out: Mutex<(Vec<Co>, Vec<(f64, f64, f64, f64, f64, usize, u8)>, [[usize; 4]; 130], usize, f64, usize)> =
        Mutex::new((vec![], vec![], [[0; 4]; 130], 0, 9., 0));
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
                let tb = std::time::Instant::now();
                let mut hh = q.h;
                for r in &reduced {
                    if (r.0 - b0.x.h).abs() < 1e-6 && (r.1 - b0.y.h).abs() < 1e-6 {
                        hh = hh.min(r.2)
                    }
                }
                let kb = match cb.k(&b0) {
                    Some(k) => k,
                    None => {
                        out.lock().unwrap().1.push((b0.x.h, b0.y.h, b0.h, b0.r, 0., 0, 8));
                        continue;
                    }
                };
                let mut p: Vec<(S, u8)> = vec![(b0, 3)];
                let mut co = vec![];
                let mut ec = vec![];
                let mut fi = vec![];
                let mut n = 0;
                let mut hmin = 9f64;
                let mut reasons = [0usize; 10];
                let mut rp = 9f64;
                while let Some((mut b, sides_left)) = p.pop() {
                    n += 1;
                    if tb.elapsed().as_secs_f64() > tmax {
                        ec.push((b.x.h, b.y.h, b.h, b.r, sides_left as f64, n, 7));
                        break;
                    }
                    let (mut fe, sg) = match mo.tighten(&mut b) {
                        Ok(Some(z)) => z,
                        Ok(None) => continue,
                        Err(_) => {
                            reasons[9] += 1;
                            if b.h < 1e-29 || n > 200000 {
                                ec.push((b.x.h, b.y.h, b.h, b.r, 0., 0, 9));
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
                    hmin = hmin.min(b.h);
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
                        match if young {
                            young_tips(&mo, &q, &b, &fe, tiny)
                        } else {
                            follow_side(&mo, &q, &b, &fe, sd, hh, tiny)
                        } {
                            R::End(j, m, l, rq) => {
                                rp = rp.min(rq);
                                if m == 0 {
                                    ec.push((b.x.h, b.y.h, b.h, b.r, sd, j, 0))
                                } else {
                                    fi.push((j, m))
                                }
                                for (j, r, length, w, xs) in l {
                                    co.push(Co { id: i, b, fe, j, sd, r, l: length, w, xs, h: hh })
                                }
                            }
                            R::Split(m, j) => {
                                reasons[m as usize] += 1;
                                if dbg {
                                    println!("split {m} step {j} x {:e} h {:.1e} r {:.1e}", b.x.h, b.h, b.r)
                                }
                                if tiny || n > 200000 {
                                    ec.push((b.x.h, b.y.h, b.h, b.r, sd, j, m));
                                    continue;
                                }
                                let v = if b.r > 1e6 * b.h + 1e-13 { split_length(&b) } else { split_height(&b) };
                                p.extend(v.iter().map(|z| (*z, bit)))
                            }
                        }
                    }
                    if n > 200000 {
                        break;
                    }
                }
                // virtual folds of the band: band thickened by the distance leaf - prolongation (gap.rs), followed
                // on both sides
                let (mut nv, mut cv, mut fv, mut dv) = (0usize, vec![], vec![], 9f64);
                for z in co.iter().filter(|_| virt) {
                    let z: &Co = z;
                    let (v, _) = virtual_folds::list_virtual_folds(&mo, &z.b, &z.fe, z.h);
                    let v = match v.iter().find(|v| v.j == z.j) {
                        Some(v) => v,
                        None => {
                            ec.push((z.b.x.h, z.b.y.h, z.b.h, z.b.r, z.sd, z.j, 6));
                            continue;
                        }
                    };
                    nv += 1;
                    dv = dv.min(v.dist);
                    let mut p: Vec<(S, u8)> = vec![(v.s, 3)];
                    let mut n2 = 0;
                    while let Some((b, sides_left)) = p.pop() {
                        n2 += 1;
                        for (bit, sd) in [(1u8, 1f64), (2, -1.)] {
                            if sides_left & bit == 0 {
                                continue;
                            }
                            match follow_side(&mo, &q, &b, &v.fe, sd, q.h, b.h < 1e-26) {
                                R::End(j, m, l, _) => {
                                    if m == 0 {
                                        ec.push((b.x.h, b.y.h, b.h, b.r, sd, j, 5))
                                    } else {
                                        fv.push((j, m))
                                    }
                                    for t in l {
                                        cv.push((z.j, t.0, t.1.mig()))
                                    }
                                }
                                R::Split(m, j) => {
                                    if n2 > 20000 {
                                        ec.push((b.x.h, b.y.h, b.h, b.r, sd, j, m + 20));
                                        continue;
                                    }
                                    let v = if b.r > 10. * b.h { split_length(&b) } else { split_height(&b) };
                                    p.extend(v.iter().map(|z| (*z, bit)))
                                }
                            }
                        }
                    }
                }
                if slow && tb.elapsed().as_secs_f64() > 0.1 {
                    println!(
                        "SLOW time {:.2} s x {:e} y {:e} n {n} splits \
{reasons:?} r {:.1e} ends {:?} hmin {hmin:.1e} ec {:?}",
                        tb.elapsed().as_secs_f64(),
                        b0.x.h,
                        b0.y.h,
                        b0.r,
                        fi.last(),
                        ec.first()
                    );
                }
                {
                    let mut o = vt.lock().unwrap();
                    o.0 += nv;
                    o.1.extend(cv);
                    for (_, m) in fv {
                        o.2[m as usize] += 1
                    }
                    o.3 = o.3.min(dv);
                    o.4 = o.4.min(rp)
                }
                let mut o = out.lock().unwrap();
                o.0.extend(co);
                o.1.extend(ec);
                for (j, m) in fi {
                    o.2[j][m as usize] += 1
                }
                o.3 += n;
                o.4 = o.4.min(hmin);
                o.5 = o.5.max(n);
            });
        }
    });
    let (mut v, e, f, n, hmin, nm) = out.into_inner().unwrap();
    println!(
        "(C5): {} bands, {} after further cuts (at most {} for \
one band, min thickness {:.1e}), undecided {}; time \
{:.1} s",
        bs.len(),
        n,
        nm,
        hmin,
        e.len(),
        td.elapsed().as_secs_f64()
    );
    for z in e.iter().take(12) {
        println!("   {z:?}")
    }
    if !young {
        println!(
            "ends: steps {:?} to {:?}; end 1: {}, end 2: {}, end 3: {}",
            (0..130).find(|&j| f[j] != [0; 4]),
            (0..130).rev().find(|&j| f[j] != [0; 4]),
            f.iter().map(|z| z[1]).sum::<usize>(),
            f.iter().map(|z| z[2]).sum::<usize>(),
            f.iter().map(|z| z[3]).sum::<usize>()
        )
    }
    v.sort_by(|a, b| {
        (a.j, a.b.x.h, a.b.y.h, a.b.y.l, a.sd).partial_cmp(&(b.j, b.b.x.h, b.b.y.h, b.b.y.l, b.sd)).unwrap()
    });
    let mut hj = std::collections::BTreeMap::new();
    for z in &v {
        *hj.entry(z.j).or_insert(0) += 1
    }
    // id x.h x.l y.h y.l m r h m.lo m.hi k.lo k.hi side step r.lo r.hi half-hole.lo .hi W.lo .hi
    // X*-fold.lo .hi H
    let mut w = String::new();
    for z in &v {
        w += &format!(
            "{} {:e} {:e} {:e} {:e} {:e} {:e} {:e} {:e} {:e} {:e} \
{:e} {} {} {:e} {:e} {:e} {:e} {:e} {:e} {:e} {:e} \
{:e}\n",
            z.id,
            z.b.x.h,
            z.b.x.l,
            z.b.y.h,
            z.b.y.l,
            z.b.m,
            z.b.r,
            z.b.h,
            z.fe.m.lo,
            z.fe.m.hi,
            z.fe.k.lo,
            z.fe.k.hi,
            z.sd,
            z.j,
            z.r.lo,
            z.r.hi,
            z.l.lo,
            z.l.hi,
            z.w.lo,
            z.w.hi,
            z.xs.lo,
            z.xs.hi,
            z.h
        )
    }
    std::fs::write(&a[5], w).unwrap();
    let mut u: Vec<(usize, usize, i8)> = v.iter().map(|z| (z.id, z.j, z.sd as i8)).collect();
    u.sort();
    u.dedup();
    let mut u2: Vec<(usize, usize)> = u.iter().map(|z| (z.0, z.1)).collect();
    u2.dedup();
    println!(
        "pieces {}; triples (band, side, step): {}; pairs \
(band, step): {}; pieces by step {:?}",
        v.len(),
        u.len(),
        u2.len(),
        hj
    );
    if young {
        println!(
            "young tips: |D| from {:.4e} to {:.4e}",
            v.iter().map(|z| z.r.mig()).fold(9., f64::min),
            v.iter().map(|z| z.r.mag()).fold(0., f64::max)
        );
        return;
    }
    println!(
        "tip at >= {:.4e} from the virtual fold (|D|), X* at >= \
{:.4e}, overlaps {}",
        v.iter().map(|z| z.r.mig()).fold(9., f64::min),
        v.iter().map(|z| z.xs.lo).fold(9., f64::min),
        v.iter().filter(|z| z.r.hi >= 0.).count()
    );
    let mut w: Vec<&Co> = v.iter().collect();
    w.sort_by(|a, b| a.r.mig().partial_cmp(&b.r.mig()).unwrap());
    for z in w.iter().take(12) {
        println!(
            "   step {} x {:e} y {:e} side {} tip-fold {:.4e} \
{:.4e} half-hole {:.3e} {:.3e} W {:.3e} h {:.1e}",
            z.j,
            z.b.x.h,
            z.b.y.h,
            z.sd,
            z.r.lo,
            z.r.hi,
            z.l.lo,
            z.l.hi,
            z.w.mig(),
            z.b.h
        )
    }
    let (nv, cv, fv, dv, rp) = vt.into_inner().unwrap();
    println!(
        "fold on the side of the leaf, half-hole <{:.1e}: at >= \
{rp:.4e} (|D|) from the tip",
        q.ell
    );
    if virt {
        println!(
            "prolonged lines: {nv} pieces followed on both sides, \
ends 1, 2, 3: {:?}; new prolongations {} {:?}; virtual \
fold at >= {dv:.4e} (distance) from the tip",
            &fv[1..],
            cv.len(),
            cv.iter().take(6).collect::<Vec<_>>()
        );
    }
}
