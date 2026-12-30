// Fact (C11): connection with the stable manifold of the fixed point p.
//
// STATEMENT. V is the arc of W^s(p) through p with |y-y_p|<=.1. For every line, side and d in {0,2e-5,...,1.4e-4}, the
// arc of leaf between the distances d and d+1.1e-4 contains an arc that crosses V after at most jmax steps and stays at
// distance >ec from every fold until then.
//
// METHOD. V is enclosed as a graph x=v(y) (cone condition for DF^-1, then iteration of the functional equation). The
// crossing is first searched in plain floating point; it is then proved with intervals: the two ends of an arc [s1,s2]
// are on two different sides of V, and the whole arc avoids the folds. If the curvature of the band is too uncertain,
// its interval is cut in two.
//
// ERROR TERMS. engine.rs; the width of the enclosure of V (printed).
//
// USAGE.  c11 table.bin hmax threads [max_step] [distance]     used: hmax=1e-12
// OUTPUT. The enclosure of p and V, then "0 not certified" and the largest number of steps.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
mod engine;
use engine::*;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
/// enclosure of the fixed point p and of V=W^s(p), |y-yp|<=0.1, as a graph x=v(y)
struct Ws {
    xp: I,
    yp: I,
    sg: I,
}
impl Ws {
    /// encloses p and V
    fn new(c: &C) -> Ws {
        // 1.4x^2+.7x-1=0
        let d = (q(49, 100) + q(28, 5)).sqrt();
        let xp = (d - q(7, 10)) / c.a28;
        let yp = c.b * xp;
        // cone of directions: if q and F(q) are in |x-xp|<=0.07, then DF^-1 maps sigma'=[.4,.7] into itself:
        // V is a graph x=v(y) with slope in sg
        let bx = xp + sym(0.07);
        let mut sg = iv(0.4, 0.7);
        for _ in 0..30 {
            let n = pt(1.) / (c.b * sg + c.a28 * bx);
            assert!(n.lo >= sg.lo && n.hi <= sg.hi);
            sg = n;
        }
        assert!((sg * sym(0.1)).mag() < 0.07);
        Ws { xp, yp, sg }
    }
    /// y -> v(y): v(y) satisfies y=v(.3x)-1+1.4x^2, x=v(y)
    fn v(&self, c: &C, y: I, n: usize) -> I {
        let x = self.xp + self.sg * (y - self.yp);
        if n == 0 {
            return x;
        }
        let w = self.v(c, c.b * x, n - 1);
        let z = ((pt(1.) + y - w) / c.a14).sqrt();
        z.meet(x).unwrap()
    }
}
const XP: f64 = 0.63135447708950465;
/// the function v in plain floating point
fn vn(y: f64) -> f64 {
    let mut x = XP + 0.52 * (y - 0.3 * XP);
    for _ in 0..4 {
        let w = XP + 0.52 * 0.3 * (x - XP);
        x = ((1. + y - w) / 1.4).max(0.).sqrt()
    }
    x
}
/// the map F in plain floating point
fn fd(p: (f64, f64)) -> (f64, f64) {
    (1. - 1.4 * p.0 * p.0 + p.1, 0.3 * p.0)
}
/// D in plain floating point
fn dn_(p: (f64, f64), m: f64) -> (f64, f64) {
    let mut o = [0f64; 26];
    let mut z = fd(p);
    for k in 0..26 {
        o[k] = z.0;
        z = fd(z)
    }
    let mut s = 0.5;
    for k in (0..26).rev() {
        s = 1. / (0.3 * s + 2.8 * o[k])
    }
    ((m - 0.3 * s) / 2.8 - p.0, s)
}
struct Case {
    s1: f64,
    s2: f64,
    j: usize,
}
/// numerical search for a crossing of V by the arc [sa,sb] (sign included)
fn search(
    b: &S,
    m: f64,
    k: f64,
    k1: f64,
    sd: f64,
    d: f64,
    jmax: usize,
    ec: f64,
    eta: f64,
    rank: usize,
) -> Option<Case> {
    const N: usize = 160;
    let sv: Vec<f64> = (0..=N).map(|i| sd * (d + 1.1e-4 * (i as f64 + 0.5) / (N as f64 + 1.))).collect();
    let pq =
        |s: f64| ((b.x.h + s, b.y.h + m * s + 0.5 * k * s * s + k1 * s * s * s / 6.), m + k * s + 0.5 * k1 * s * s);
    let mut p: Vec<_> = sv
        .iter()
        .map(|&s| {
            let (q, mu) = pq(s);
            (q, mu, true, 1f64)
        })
        .collect();
    let mut seen = 0;
    for j in 1..=jmax {
        for z in p.iter_mut() {
            if z.2 {
                let g = z.1 - 2.8 * z.0 .0;
                z.3 *= g;
                z.0 = fd(z.0);
                z.1 = 0.3 / g;
                if z.0 .0.abs() > 1.5 {
                    z.2 = false
                } else if z.0 .0.abs() < 0.13 && z.1.abs() < 0.27 {
                    let (dd, s) = dn_(z.0, z.1);
                    if s > 0.26 && s < 0.47 && dd.abs() < ec * 1.08 {
                        z.2 = false
                    }
                }
            }
        }
        for i in 0..N {
            let (a, c) = (p[i], p[i + 1]);
            if !a.2 || !c.2 {
                continue;
            }
            let sa = a.0 .0 - vn(a.0 .1);
            let sc = c.0 .0 - vn(c.0 .1);
            let yp = 0.3 * XP;
            if (a.0 .1 - yp).abs() < 0.06
                && (c.0 .1 - yp).abs() < 0.06
                && sa * sc < 0.
                && (sa - sc).abs() < 0.35
                && a.3 * c.3 > 0.
            {
                seen += 1;
                if seen <= rank {
                    continue;
                }
                let t = sa / (sa - sc);
                let s0 = sv[i] + t * (sv[i + 1] - sv[i]);
                let g = (a.3 + t * (c.3 - a.3)).abs();
                let e = eta / g;
                let (lo, hi) = (sd * d, sd * (d + 1.1e-4));
                let (lo, hi) = (lo.min(hi), lo.max(hi));
                let (s1, s2) = (s0 - e, s0 + e);
                if s1 < lo || s2 > hi {
                    continue;
                }
                return Some(Case { s1, s2, j });
            }
        }
    }
    None
}
struct Cx<'a> {
    mo: Mo<'a>,
    ws: Ws,
    ec: f64,
    jmax: usize,
}
impl<'a> Cx<'a> {
    /// the whole arc stays at |D|>ec at the times 1..j and its image at time j is in |y-yp|<=0.1
    fn far(&self, b: &S, fe: &Fe, s1: f64, s2: f64, j: usize, pr: usize) -> bool {
        let mut mm = 1usize;
        for _ in 0..1 {
            let o = self.mo.follow(b, fe, s1, s2, j + 26, false, 0.2);
            let mut ok = o.len() > j && (o[j].y - self.ws.yp).mag() <= 0.1;
            if ok {
                for i in 1..=j {
                    let x = o[i].x;
                    if x.mig() > 0.12 || o[i].mu.mig() > 0.25 {
                        continue;
                    }
                    let sg = self.mo.sig(&o, i);
                    match sg {
                        None => {
                            ok = false;
                            break;
                        }
                        Some(sg) => {
                            if ordinary(sg) {
                                continue;
                            }
                            let d = (o[i].mu - self.mo.c.b * sg) / self.mo.c.a28 - x;
                            if d.mig() <= self.ec {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
            }
            if ok {
                return true;
            }
            mm += 1;
        }
        let _ = mm;
        if pr == 0 {
            return false;
        }
        let sm = 0.5 * (s1 + s2);
        self.far(b, fe, s1, sm, j, pr - 1) && self.far(b, fe, sm, s2, j, pr - 1)
    }
    /// side of V on which the image at step j of the point s is: 1, -1, or 0 if unknown
    fn side(&self, b: &S, fe: &Fe, s: f64, j: usize) -> i32 {
        let o = self.mo.follow(b, fe, s, s, j, false, 0.2);
        if o.len() <= j {
            return 0;
        }
        let (x, y) = (o[j].x, o[j].y);
        if (y - self.ws.yp).mag() > 0.1 {
            return 0;
        }
        let e = x - self.ws.v(&self.mo.c, y, 3);
        if e.lo > 0. {
            1
        } else if e.hi < 0. {
            -1
        } else {
            0
        }
    }
    /// proves one case; if this fails, cuts the interval of the curvature and tries again
    fn attempt(&self, b: &S, f: &Fe, sd: f64, d: f64, pr: usize) -> Result<usize, (f64, f64, usize)> {
        let mut dj = 0;
        for rank in 0..3 {
            for eta in [0.01, 0.04, 0.1] {
                let c = match search(b, f.m.mid(), f.k.mid(), f.k1.mid(), sd, d, self.jmax, self.ec, eta, rank) {
                    Some(c) => c,
                    None => continue,
                };
                dj = c.j;
                let (u, v) = (self.side(b, f, c.s1, c.j), self.side(b, f, c.s2, c.j));
                if u * v != -1 {
                    continue;
                }
                if self.far(b, f, c.s1, c.s2, c.j, 6) {
                    return Ok(c.j);
                }
            }
        }
        if pr == 0 {
            return Err((f.k.mid(), f.k1.mid(), dj));
        }
        let s = d + 5e-5;
        let (g, h) = if f.k.w() > f.k1.w() * s / 3. {
            let m = f.k.mid();
            (Fe { k: iv(f.k.lo, m), ..*f }, Fe { k: iv(m, f.k.hi), ..*f })
        } else {
            let m = f.k1.mid();
            (Fe { k1: iv(f.k1.lo, m), ..*f }, Fe { k1: iv(m, f.k1.hi), ..*f })
        };
        let a = self.attempt(b, &g, sd, d, pr - 1)?;
        let c = self.attempt(b, &h, sd, d, pr - 1)?;
        Ok(a.max(c))
    }
}
/// list of the bands, eight distances d on both sides, output
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let jmax = a.get(4).map(|s| s.parse().unwrap()).unwrap_or(65);
    let ec = a.get(5).map(|s| s.parse().unwrap()).unwrap_or(3.63e-4);
    let c = consts();
    let cx = Cx { mo: Mo { t: &t, c }, ws: Ws::new(&c), ec, jmax };
    println!(
        "p=({:.15},{:.15}) up to {:.1e}, V has inverse slope in \
[{:.4},{:.4}], enclosed up to {:.1e}",
        cx.ws.xp.mid(),
        cx.ws.yp.mid(),
        cx.ws.xp.w(),
        cx.ws.sg.lo,
        cx.ws.sg.hi,
        cx.ws.v(&c, pt(cx.ws.yp.lo - 0.1), 3).w().max(cx.ws.v(&c, pt(cx.ws.yp.hi + 0.1), 3).w())
    );
    let td = std::time::Instant::now();
    let l = cover_folds(&cx.mo, hm, nf);
    println!("{} bands, {} undecided, time {:.1} s", l.0.len(), l.2, td.elapsed().as_secs_f64());
    let step: usize = std::env::var("STEP").map(|s| s.parse().unwrap()).unwrap_or(1);
    let nx = AtomicUsize::new(0);
    let r = Mutex::new((0u64, 0u64, 0usize, vec![]));
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| loop {
                let i = step * nx.fetch_add(1, Relaxed);
                if i >= l.0.len() {
                    break;
                }
                let (b, fe, _) = &l.0[i];
                if let Ok(v) = std::env::var("BAND") {
                    if (b.x.h - v.parse::<f64>().unwrap()).abs() > 1e-15 {
                        continue;
                    }
                }
                for sd in [1., -1.] {
                    for n in 0..8 {
                        let d = 2e-5 * n as f64;
                        let mut e = vec![];
                        let mut mj = 0;
                        for q in 0..8 {
                            let k =
                                iv(-0.274 + 0.0685 * q as f64 - 1e-12, -0.274 + 0.0685 * (q + 1) as f64 + 1e-12);
                            match cx.attempt(b, &Fe { k, ..*fe }, sd, d, 9) {
                                Ok(j) => mj = mj.max(j),
                                Err(x) => e.push(x),
                            }
                        }
                        let mut o = r.lock().unwrap();
                        o.0 += 1;
                        o.2 = o.2.max(mj);
                        if e.len() > 0 {
                            o.1 += 1;
                            o.3.push((b.x.h, b.y.h, sd, d, e[0]));
                        }
                    }
                }
            });
        }
    });
    let r = r.into_inner().unwrap();
    println!(
        "(C11): {} cases (band, side, d), {} not certified, \
last step {}; time {:.1} s",
        r.0,
        r.1,
        r.2,
        td.elapsed().as_secs_f64()
    );
    for z in r.3.iter().take(6) {
        println!("   {z:?}")
    }
}
