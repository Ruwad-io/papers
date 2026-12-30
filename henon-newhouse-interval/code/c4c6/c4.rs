// Fact (C4): the list of folds and the shape of the leaf next to a fold.
//
// STATEMENT. (1) Every fold of a leaf at a healthy point is in one of the 63,181 bands of the list. (2) For |s|<=l the
// second derivative of the leaf at distance s from the fold is k+k's up to an error <=k2; with l=3.2e-4 the error is
// <=5e-5, below the K2=6.5e-5 used by all other programs. With l=5.2e-4: curvature <=.113.
//
// HYPOTHESIS, closed by induction.py. At the healthy points of the arc |s|<=l, the vector i steps before is at most
// rr times the present one (i<=19), and the part of the curvature older than i steps is at most c0*.3^i+reg (reg: the
// two regions of (C6)(4), 9<=i<=19).
//
// METHOD. The curvature at time 0 is the sum of the contributions of the last n steps, computed along the past of the
// fold, and of a remaining part that is bounded by the hypothesis. The contributions and their derivative along the
// leaf are enclosed on np pieces of the arc, and an affine function is fitted.
//
// ERROR TERMS. engine.rs; the bound of the remaining part ("of which ... for the past" in the output).
//
// USAGE.  c4 table.bin hmax threads [key=value ...]        used: hmax=3e-17
//         l: length of the arc; rr, c0, reg: hypothesis; k2, kc, km, k1: accepted bounds; np, nmin, nc: subdivision.
//         Environment: STEP, OFFSET (bands OFFSET, OFFSET+STEP, ...), BAND (one abscissa), DBG, LIST=file (writes the
//         curvatures of all bands, read by the programs for (C5), (C7), (C8)).
// OUTPUT. "undecided 0" for (1); "undecided 0, outside the bounds 0" for (2).
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
mod engine;
use engine::*;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
#[derive(Clone, Copy)]
struct Q {
    l: f64,
    rr: f64,
    c0: f64,
    reg: f64,
    np: usize,
    nmin: usize,
    nc: usize,
    k2: f64,
    kc: f64,
    km: f64,
    k1: f64,
}
type V = (I, I);
/// length of a vector
fn long(w: V) -> I {
    (w.0.sq() + w.1.sq()).sqrt()
}
#[derive(Clone)]
struct Out {
    s: S,
    r: f64,
    mw: f64,
    sw: f64,
    k: I,
    k1: I,
    rest: f64,
    restc: f64,
    m: f64,
    x: f64,
    n: usize,
    sd: f64,
    xk: f64,
    xy: f64,
    sg: I,
}
fn q63() -> I {
    engine::interval::q(63, 25)
}
/// past of the fold: boxes of c_{-i}, i<=19; None if empty
fn past_boxes(mo: &Mo, s: &S) -> Option<Vec<V>> {
    let c = &mo.c;
    let (hh, rr) = (sym(s.h), sym(s.r));
    let mut b = (s.x.i() + rr, s.y.i() + pt(s.m) * rr + hh);
    let mut o = vec![b];
    let mut cc = (s.x, s.y);
    let (mut ex, mut ey) = (0f64, 0f64);
    let (mut r, mut u) = ((pt(1.), pt(s.m)), (pt(0.), pt(1.)));
    for _ in 0..19 {
        let xp = b.1 / c.b;
        let inv = |w: V| {
            let a = w.1 / c.b;
            (a, w.0 + c.a28 * xp * a)
        };
        r = inv(r);
        u = inv(u);
        let y = cc.1.f(D2::n(10.)).d(3.);
        cc = (y, cc.0.p(D2::n(-1.)).p(y.f(y).f(D2::n(7.)).d(5.)));
        let nx = up(ey * 3.34) + 1e-27;
        let ny = up(up(ex + up(2.81 * cc.0.h.abs() * nx)) + up(1.41 * nx * nx)) + 1e-27;
        ex = nx;
        ey = ny;
        let d = finv(c, b.0, b.1);
        let bb = (cc.0.i() + sym(ex) + r.0 * rr + u.0 * hh, cc.1.i() + sym(ey) + r.1 * rr + u.1 * hh);
        b = match (bb.0.meet(d.0), bb.1.meet(d.1)) {
            (Some(x), Some(y)) => (x, y),
            _ => return None,
        };
        if mo.t.is_empty(b.0, b.1) {
            return None;
        }
        if b.0.w() > 0.03 || b.1.w() > 0.03 {
            break;
        }
        o.push(b)
    }
    Some(o)
}
/// vectors w_{-i}, i=0..n, w_0=(1,m), on the boxes X (abscissas of the points at time -i); n: number
/// of steps back
fn vectors(c: &C, x: &[I], n: usize, m: I, rr: f64) -> Option<Vec<V>> {
    let mut best: Option<Vec<V>> = None;
    let mut hb = 0f64;
    for e in [(1f64, 0f64), (0., 1.), (0.75, 0.65), (0.75, -0.65)] {
        let mut h = vec![(pt(e.0), pt(e.1))];
        for i in (1..=n).rev() {
            let w = h[n - i];
            let g = (w.1 - c.a28 * x[i] * w.0, c.b * w.0);
            h.push(g)
        }
        let h0 = h[n].0;
        if h0.mig() > hb {
            hb = h0.mig();
            best = Some(h)
        }
    }
    let h = best?;
    let h0 = h[n].0;
    let mut p3 = 1f64;
    for _ in 0..n {
        p3 = up(p3 * 0.3)
    }
    // w_{-i}=H_{-i}/h_0+DF^{-i}(0,eps), |eps|<=|beta| .3^n |e|^2/|h_0|: beta=component of w_{-n} outside
    // e, <=rr|w_0|/|e|
    let ep = up(up(p3 * up(1.06 * rr)) / dn(hb * 0.98));
    let mut u = (Z0, sym(ep));
    let mut o = vec![];
    for i in 0..=n {
        let q = h[n - i];
        let mut w = if i == 0 { (pt(1.), m) } else { (q.0 / h0 + u.0, q.1 / h0 + u.1) };
        let l = sym(up(rr * 1.06));
        if i > 0 {
            w = (w.0.meet(l)?, w.1.meet(l)?);
        }
        o.push(w);
        if i < n {
            let a = u.1 / c.b;
            u = (a, u.0 + c.a28 * x[i + 1] * a);
        }
    }
    Some(o)
}
/// oriented direction: m=true, slope z; m=false, sigma=1/slope; sg: sign of the reference component
#[derive(Clone, Copy)]
struct Dir {
    m: bool,
    z: I,
    sg: f64,
}
impl Dir {
    /// unit vector of the direction
    fn unit(&self) -> V {
        let n = pt(self.sg) / (pt(1.) + self.z.sq()).sqrt();
        if self.m {
            (n, n * self.z)
        } else {
            (n * self.z, n)
        }
    }
    /// image of the direction under DF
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
/// unit tangent (u,v) at time -i, stretch g from -i to -i+1, length l=|w_{-i}| (|w_0,x|=1)
#[derive(Clone, Copy)]
struct Tr {
    u: I,
    v: I,
    g: I,
    l: I,
}
/// from the rough direction of w_{-n} the directions become sharper from one step to the next; the
/// lengths are products of the stretches, counted from time 0
fn past_tangents(c: &C, x: &[I], w: &[V], n: usize, m: I) -> Option<Vec<Tr>> {
    let z = w[n];
    let d = if z.0.mig() >= z.1.mig() {
        if z.0.mig() <= 0. {
            return None;
        }
        Dir { m: true, z: z.1 / z.0, sg: z.0.lo.signum() }
    } else {
        Dir { m: false, z: z.0 / z.1, sg: z.1.lo.signum() }
    };
    let mut ds = vec![d];
    for i in (1..=n).rev() {
        let d = ds[n - i].step(c, x[i])?;
        ds.push(d)
    }
    let f = ds[n];
    if !f.m {
        return None;
    }
    let sf = f.sg;
    let mut o: Vec<Tr> = vec![];
    let one = (pt(1.) + m.sq()).sqrt();
    for i in 0..=n {
        let d = if i == 0 { Dir { m: true, z: f.z.meet(m)?, sg: sf } } else { ds[n - i] };
        let (u, v) = d.unit();
        let (u, v) = (u * pt(sf), v * pt(sf));
        let gx = v - c.a28 * x[i] * u;
        let g = if d.m {
            (((d.z - c.a28 * x[i]).sq() + c.b.sq()) / (pt(1.) + d.z.sq())).sqrt()
        } else {
            (((pt(1.) - c.a28 * x[i] * d.z).sq() + c.b.sq() * d.z.sq()) / (pt(1.) + d.z.sq())).sqrt()
        };
        let _ = gx;
        if g.lo <= 0. {
            return None;
        }
        let l = if i == 0 { one } else { (o[i - 1].l / g).meet(long(w[i]))? };
        o.push(Tr { u, v, g, l })
    }
    Some(o)
}
/// recent curvature ks (the last n steps) and its derivative by length, at time 0; old(n): upper
/// bound of the remaining part
fn recent_curvature(c: &C, x: &[I], t: &[Tr], n: usize, old: f64) -> Option<(I, I)> {
    let (mut ks, mut sd) = (Z0, Z0);
    let l0 = t[0].l;
    for i in (1..=n).rev() {
        let Tr { u, v, g, l } = t[i];
        // part older than n steps, seen at time -i: at most old/.3^i (|w_0|/|w_{-i}|)^3
        let mut p = 1f64;
        for _ in 0..i {
            p = dn(p * 0.3)
        }
        let r = l0 / l;
        let pp = ((pt(old) / pt(p)) * (r.sq() * r)).hi;
        let k = ks + sym(pp);
        let gx = v - c.a28 * x[i] * u;
        let gy = c.b * u;
        let g2 = g.sq();
        let g3 = g2 * g;
        let a = (gx * (k * (c.a28 * x[i] * v + u) - c.a28 * u.sq()) - gy * (c.b * k * v)) / g2;
        let nks = (c.c084 * u * u.sq() - c.b * ks) / g3;
        let np = (q63() * u.sq() * (-(k * v)) - c.b * sd) / g3;
        sd = (np - pt(3.) * nks * a) / g;
        ks = nks;
    }
    Some((ks, sd))
}
/// one band: tightens it, then encloses the curvature on the arc |s|<=l
fn process(mo: &Mo, q: &Q, b0: &S) -> Result<Option<Out>, u8> {
    let c = &mo.c;
    let mut s = *b0;
    let mut fe;
    let mut sg;
    loop {
        let r0 = s.r;
        match mo.tighten(&mut s) {
            Ok(None) => return Ok(None),
            Ok(Some(z)) => {
                fe = z.0;
                sg = z.1
            }
            Err(_) => return Err(1),
        }
        if s.r > 0.7 * r0 {
            break;
        }
    }
    let cb = match past_boxes(mo, &s) {
        Some(z) => z,
        None => return Ok(None),
    };
    let nn = cb.len() - 1;
    if nn < q.nmin {
        return Err(2);
    }
    let old = |k: usize| {
        let mut t = q.c0;
        for _ in 0..k {
            t = up(t * 0.3)
        }
        up(t + q.reg)
    };
    // on the whole arc: intersection of the enclosures obtained for all numbers n of steps back
    let mm = fe.m + sym(up(0.275 * q.l));
    let l = up(q.l);
    let bo = up(up(q.rr * 1.04) * l);
    let mut ww: Vec<V> = vec![(sym(up(1.06 * q.rr)), sym(up(1.06 * q.rr))); nn + 1];
    ww[0] = (pt(1.), mm);
    let mut start = vec![];
    let intersect_all = |x: &[I], m: I, ww: &mut Vec<V>| -> bool {
        for n in (8..=nn).rev() {
            if let Some(z) = vectors(c, x, n, m, q.rr) {
                for i in 1..=n {
                    match (ww[i].0.meet(z[i].0), ww[i].1.meet(z[i].1)) {
                        (Some(a), Some(b)) => ww[i] = (a, b),
                        _ => return false,
                    }
                }
            }
        }
        true
    };
    for round in 0..3 {
        let x: Vec<I> =
            (0..=nn).map(|i| cb[i].0 + sym(if i == 0 { l } else { bo }).meet(sym(l) * ww[i].0).unwrap()).collect();
        if !intersect_all(&x, mm, &mut ww) {
            return Ok(None);
        }
        start = (q.nc..=nn)
            .filter(|&i| {
                let z = long(ww[i]);
                z.lo > 0. && z.hi < 2. * z.lo
            })
            .collect();
        for &n in &start {
            if let Some(t) = past_tangents(c, &x, &ww, n, mm) {
                for i in 1..=n {
                    match (ww[i].0.meet(t[i].l * t[i].u), ww[i].1.meet(t[i].l * t[i].v)) {
                        (Some(a), Some(b)) => ww[i] = (a, b),
                        _ => return Ok(None),
                    }
                }
            }
        }
        let _ = round;
    }
    if std::env::var("DBG").is_ok() {
        println!("nn {nn} start {start:?} r {:.1e} h {:.1e} m {:.1e}", s.r, s.h, fe.m.w());
        for i in 0..=nn {
            let z = long(ww[i]);
            println!(
                "  {i} box {:.1e} |w| {:.3e} {:.3e}  wx {:.3e} {:.3e}",
                cb[i].0.w(),
                z.lo,
                z.hi,
                ww[i].0.lo,
                ww[i].0.hi
            )
        }
    }
    if start.is_empty() {
        return Err(4);
    }
    // one n for the whole arc (otherwise "recent curvature" would change its meaning from one piece to
    // the next); we keep the best n
    let np = q.np;
    let ds = l / np as f64;
    let uu = up(up(1. + up(fe.m.mag() + 1e-4).powi(2)).powf(1.5)) * (1. + 1e-12);
    let mut best: Option<Out> = None;
    let mo_x: Vec<(Vec<I>, I)> = [1f64, -1.]
        .iter()
        .flat_map(|&dir| (0..np).map(move |p| (dir, p)))
        .map(|(dir, p)| {
            let (a, e) = (ds * p as f64, up(ds * (p + 1) as f64));
            let si = if dir > 0. { iv(a, e) } else { iv(-e, -a) };
            ((0..=nn).map(|i| cb[i].0 + si * ww[i].0).collect(), fe.m + si * iv(-0.275, 0.275))
        })
        .collect();
    'n: for &n in start.iter().rev() {
        let od = old(n);
        let mut ys: Vec<(I, I)> = vec![];
        let mut k00: Option<I> = None;
        let mut sdm = 0f64;
        let (mut xk, mut xy) = (0f64, 0f64);
        // direct maxima on the arc
        for (p, (x, m)) in mo_x.iter().enumerate() {
            let m = *m;
            let (ks, sd) = match past_tangents(c, x, &ww, n, m).and_then(|t| recent_curvature(c, x, &t, n, od)) {
                Some(z) => z,
                None => continue 'n,
            };
            sdm = sdm.max(sd.mag());
            let one = pt(1.) + m.sq();
            let ra = one.sqrt();
            let u3 = one * ra;
            let y2 = (ks + sym(od)) * u3;
            xk = xk.max((ks + sym(od)).mag());
            xy = xy.max(y2.mag());

            // derivatives by the abscissa: y''_rec=ks u^{3/2}, and curvature ks
            ys.push((sd * ra * u3 + pt(3.) * ks * m * y2 * ra, sd * ra));
            if p % np == 0 {
                let z = ks * u3;
                k00 = Some(match k00 {
                    None => z,
                    Some(t) => match z.meet(t) {
                        Some(t) => t,
                        None => return Err(7),
                    },
                })
            }
        }
        // affine fit: k1 = derivative at the centre; error = integral of (derivative-k1), enclosed piece by
        // piece, then recentred
        let aj = |d: &dyn Fn(usize) -> I| -> (f64, f64) {
            let k1 = d(0).hull(d(np)).mid();
            let (mut hi, mut lo) = (0f64, 0f64);
            for dir in 0..2 {
                let (mut a, mut b) = (0f64, 0f64);
                for p in 0..np {
                    let z = (d(dir * np + p) - pt(k1)) * iv(0., up(ds));
                    let z = if dir == 0 { z } else { -z };
                    a = up(a + z.hi);
                    b = dn(b + z.lo);
                    hi = hi.max(a);
                    lo = lo.min(b);
                }
            }
            (k1, up(0.5 * (hi - lo)))
        };
        let (k1, e1) = aj(&|i| ys[i].0);
        let (_, e2) = aj(&|i| ys[i].1);
        let rest = up(e1 + up(od * uu));
        if best.as_ref().map(|z| rest < z.rest).unwrap_or(true) {
            best = Some(Out {
                s,
                r: s.r,
                mw: fe.m.w(),
                sw: sg.w(),
                k: k00.unwrap() + sym(up(2. * e1)),
                k1: pt(k1),
                rest,
                restc: up(e2 + od),
                m: fe.m.mag(),
                x: s.x.h,
                n,
                sd: sdm,
                xk,
                xy,
                sg,
            })
        }
    }
    match best {
        Some(z) => Ok(Some(z)),
        None => Err(6),
    }
}
/// builds the list, then treats the bands on several threads and prints the bounds
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let mut q = Q {
        l: 3.2e-4,
        rr: 1.,
        c0: 6.3,
        reg: 3.6e-5,
        np: 16,
        nmin: 12,
        nc: 11,
        k2: 6.5e-5,
        kc: 5.8e-5,
        km: 0.274,
        k1: 68.,
    };
    for m in a.iter().skip(4) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "l" => q.l = v,
            "rr" => q.rr = v,
            "c0" => q.c0 = v,
            "reg" => q.reg = v,
            "np" => q.np = v as usize,
            "nmin" => q.nmin = v as usize,
            "nc" => q.nc = v as usize,
            "k2" => q.k2 = v,
            "kc" => q.kc = v,
            "km" => q.km = v,
            "k1" => q.k1 = v,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
    let c = consts();
    let mo = Mo { t: &t, c };
    let td = std::time::Instant::now();
    let l = cover_folds(&mo, hm, nf);
    println!(
        "(C4)(1): {} bands examined, {} kept, {} undecided, time {:.1} s",
        l.1,
        l.0.len(),
        l.2,
        td.elapsed().as_secs_f64()
    );
    let bs = l.0;
    let step: usize = std::env::var("STEP").map(|s| s.parse().unwrap()).unwrap_or(1);
    let dec: usize = std::env::var("OFFSET").map(|s| s.parse().unwrap()).unwrap_or(0);
    let bd = std::env::var("BAND").ok().map(|s| s.parse::<f64>().unwrap());
    let nx = AtomicUsize::new(0);
    let tot = Mutex::new((vec![], vec![], 0usize, 0usize));
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| loop {
                let i = dec + step * nx.fetch_add(1, Relaxed);
                if i >= bs.len() {
                    break;
                }
                let b = bs[i].0;
                if let Some(v) = bd {
                    if (b.x.h - v).abs() > 2e-10 {
                        continue;
                    }
                }
                let r = process(&mo, &q, &b);
                let mut o = tot.lock().unwrap();
                o.2 += 1;
                match r {
                    Ok(Some(z)) => o.0.push(z),
                    Ok(None) => o.3 += 1,
                    Err(e) => o.1.push((e, b.x.h, b.y.h)),
                }
            });
        }
    });
    let (v, e, n, vd) = tot.into_inner().unwrap();
    let mx = |f: &dyn Fn(&Out) -> f64| v.iter().map(|z| f(z)).fold(0f64, f64::max);
    let ko = v
        .iter()
        .filter(|z| !(z.rest <= q.k2 && z.restc <= q.kc && z.k.mag() <= q.km && z.k1.mag() <= q.k1))
        .count();
    // read by check_c4c6.py and c8.rs
    if let Ok(f) = std::env::var("LIST") {
        let mut w = String::new();
        for z in &v {
            w += &format!(
                "{:e} {:e} {:e} {:e} {:e} {:e} {:e} {:e} {:e} {:e}\n",
                z.s.x.h,
                z.s.x.l,
                z.s.y.h,
                z.s.y.l,
                z.s.m,
                z.r,
                z.k.lo,
                z.k.hi,
                z.k1.mid(),
                z.rest
            )
        }
        std::fs::write(f, w).unwrap()
    }
    println!(
        "(C4)(2): {} bands, {} without fold after tightening, \
undecided {}, outside the bounds {}; time {:.1} s",
        n,
        vd,
        e.len(),
        ko,
        td.elapsed().as_secs_f64()
    );
    let mut h = std::collections::BTreeMap::new();
    for z in &e {
        *h.entry(z.0).or_insert(0) += 1
    }
    println!("   reasons {:?} {:?}", h, e.iter().take(4).collect::<Vec<_>>());
    for (name, f) in [("half-length r", 0), ("slope", 1), ("sigma(E)", 2)] {
        let mut p: Vec<f64> = v.iter().map(|z| [z.r, z.mw, z.sw][f]).collect();
        if p.is_empty() {
            return;
        }
        p.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let l = p.len() - 1;
        println!(
            "   uncertainty of {name}: 50/90/99/100 % = {:.1e} \
{:.1e} {:.1e} {:.1e}",
            p[l / 2],
            p[l * 9 / 10],
            p[l * 99 / 100],
            p[l]
        )
    }
    println!(
        "|m| <= {:.4}, |x| <= {:.4}, |y''(c)| <= {:.4}, fitted \
|y'''| <= {:.3}, derivative of the recent curvature <= \
{:.3}",
        mx(&|z| z.m),
        mx(&|z| z.x.abs()),
        mx(&|z| z.k.mag()),
        mx(&|z| z.k1.mag()),
        mx(&|z| z.sd)
    );
    println!(
        "at the folds: sigma(E) in [{:.4},{:.4}]",
        dn(v.iter().map(|z| z.sg.lo).fold(9., f64::min) - 5e-5),
        up(v.iter().map(|z| z.sg.hi).fold(0., f64::max) + 5e-5)
    );
    println!(
        "direct maxima on |s|<={:e}, past included: curvature \
<= {:.4}, y'' <= {:.4}",
        q.l,
        up(mx(&|z| z.xk) + 5e-5),
        up(mx(&|z| z.xy) + 5e-5)
    );
    println!(
        "distance to k+k's on |s|<={:e}: y'' <= {:.3e}, \
curvature <= {:.3e} (of which {:.2e} for the past); \
steps back >= {}",
        q.l,
        mx(&|z| z.rest),
        mx(&|z| z.restc),
        q.reg,
        v.iter().map(|z| z.n).min().unwrap()
    );
    let mut p: Vec<&Out> = v.iter().collect();
    p.sort_by(|a, b| b.rest.partial_cmp(&a.rest).unwrap());
    for z in p.iter().take(3) {
        println!(
            "   worst: x {:.12} distance {:.3e} k {:.4} k' {:.3} n {}",
            z.x,
            z.rest,
            z.k.mid(),
            z.k1.mid(),
            z.n
        )
    }
}
