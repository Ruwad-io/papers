// Fact (C6): blocks that start at distance d from a fold.
//
// STATEMENT. For d in [d0,d1]: the point leaves Z stretched by >=1.3, or is stopped at |D|<2.79e-4 (never before step
// 32 if d<2e-8). At the end of the block it is healthy: slope, curvature, old part of the curvature, domination by the
// earlier vectors. Transit at a passage only happens at steps <=31. With z=d*stretch and A as in (C3'): |zA-1| is
// bounded at the exit and at the arrivals at |D|<1e-3. The thresholds are the fields of the structure Q below.
//
// METHOD. The arc between the fold and the point is followed by ../c9c11/fold_arc.rs on cells [sa,sb] of distances,
// for each band of the list and each side. v_j=(dx_j,.3dx_{j-1}) is the derivative of F^j along the leaf by the
// abscissa s at the start; det_j=v_j^v_j' satisfies det_0=y'', det_{j+1}=-.3det_j+.84dx_j^3, and the curvature is
// det/|v|^3. The part due to y'' at the start is kept apart ("old part"). A cell that is not decided is cut.
//
// ERROR TERMS. engine.rs, fold_arc.rs; K2 for the second derivative at the start.
//
// USAGE.  c6 table.bin hmax threads d0 d1 [key=value ...]
//         virt=X*: the same for the prolonged lines of (C5), of half-width X*. Environment: STEP, OFFSET, BAND, DBG.
//         k2err=2.0e-4: (C6)(8), model curves: larger bound for the rest of the second derivative (default 6.5e-5).
// OUTPUT. "undecided 0", then the extreme values. The line "past, stops" gives, for k=1,2,..., the largest ratio
// (vector k steps before)/(present vector) at a stop; induction.py reads it.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
mod engine;
#[path = "../c9c11/fold_arc.rs"]
mod fold_arc;
#[path = "../c9c11/virtual_folds.rs"]
mod virtual_folds;
use engine::*;
use fold_arc::*;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
#[derive(Clone, Copy)]
struct Q {
    stop: f64,
    gfin: f64,
    dfin: f64,
    dfin5: f64,
    dst: f64,
    fst: f64,
    d41: f64,
    d22: f64,
    rest: f64,
    der: f64,
    za: f64,
    zd: f64,
    nmax: usize,
    nmax1: usize,
    trans: usize,
    rat: f64,
    cmax: u64,
    c0: f64,
    reg: f64,
    s22: f64,
}
pub const DEL: f64 = 2e-8;
#[derive(Clone)]
struct St {
    cell: u64,
    ind: Vec<(f64, f64, f64, usize, u8)>,
    arr: u64,
    ended: u64,
    trans: u64,
    tmax: usize,
    tdmax: f64,
    t37: usize,
    smin: usize,
    smax: usize,
    smax1: usize,
    emin: usize,
    emax: usize,
    emax1: usize,
    gfin: f64,
    dfin: f64,
    dfin5: f64,
    f: [f64; 100],
    dom: [f64; 100],
    q: [f64; 60],
    o: [f64; 60],
    rest: f64,
    der: f64,
    kar: f64,
    mar: f64,
    za: f64,
    zst: f64,
    zar: f64,
    xq: f64,
    xf: f64,
    xo: f64,
    a41: f64,
    a22: f64,
    a3: f64,
    j3: usize,
    jd: usize,
    reg: Vec<(f64, f64, usize, f64)>,
    part: u64,
}
impl St {
    /// neutral element of merge
    fn n() -> St {
        St {
            cell: 0,
            ind: vec![],
            arr: 0,
            ended: 0,
            trans: 0,
            tmax: 0,
            tdmax: 0.,
            t37: 0,
            smin: 999,
            smax: 0,
            smax1: 0,
            emin: 999,
            emax: 0,
            emax1: 0,
            gfin: 9e9,
            dfin: 0.,
            dfin5: 0.,
            f: [0.; 100],
            dom: [0.; 100],
            q: [0.; 60],
            o: [0.; 60],
            rest: 0.,
            der: 0.,
            kar: 0.,
            mar: 0.,
            za: 0.,
            zst: 0.,
            zar: 0.,
            xq: 0.,
            xf: 0.,
            xo: 0.,
            a41: 0.,
            a22: 0.,
            a3: 0.,
            j3: 999,
            jd: 999,
            reg: vec![],
            part: 0,
        }
    }
    /// joins the statistics of two sets of cells
    fn merge(&mut self, o: St) {
        self.cell += o.cell;
        self.arr += o.arr;
        self.ended += o.ended;
        self.trans += o.trans;
        self.part += o.part;
        self.ind.extend(o.ind);
        self.reg.extend(o.reg);
        for (a, b) in [
            (&mut self.tmax, o.tmax),
            (&mut self.t37, o.t37),
            (&mut self.smax, o.smax),
            (&mut self.smax1, o.smax1),
            (&mut self.emax, o.emax),
            (&mut self.emax1, o.emax1),
        ] {
            *a = (*a).max(b)
        }
        for (a, b) in
            [(&mut self.smin, o.smin), (&mut self.emin, o.emin), (&mut self.j3, o.j3), (&mut self.jd, o.jd)]
        {
            *a = (*a).min(b)
        }
        self.gfin = self.gfin.min(o.gfin);
        for (a, b) in [
            (&mut self.tdmax, o.tdmax),
            (&mut self.dfin, o.dfin),
            (&mut self.dfin5, o.dfin5),
            (&mut self.rest, o.rest),
            (&mut self.der, o.der),
            (&mut self.kar, o.kar),
            (&mut self.mar, o.mar),
            (&mut self.za, o.za),
            (&mut self.zst, o.zst),
            (&mut self.zar, o.zar),
            (&mut self.xq, o.xq),
            (&mut self.xf, o.xf),
            (&mut self.xo, o.xo),
            (&mut self.a41, o.a41),
            (&mut self.a22, o.a22),
            (&mut self.a3, o.a3),
        ] {
            *a = a.max(b)
        }
        for i in 0..100 {
            self.f[i] = self.f[i].max(o.f[i]);
            self.dom[i] = self.dom[i].max(o.dom[i]);
        }
        for i in 0..60 {
            self.q[i] = self.q[i].max(o.q[i]);
            self.o[i] = self.o[i].max(o.o[i]);
        }
    }
}
/// state at step j on one cell
#[derive(Clone, Copy)]
struct V {
    dx: I,
    ddx: I,
    e: Option<(I, I)>,
    n2: I,
    rec: I,
    det: I,
    tr: I,
    dl: I,
    old: f64,
}
/// the constant .756
fn q756() -> I {
    engine::interval::q(189, 250)
}
/// the numbers G_k of condition (H)
fn gk(k: usize) -> f64 {
    if k <= 13 {
        10.
    } else {
        1e6 * 1e4f64.powi((k / 22) as i32)
    }
}
// first step at which a growth >= 1.3 is possible for d<=delta
static JX: AtomicUsize = AtomicUsize::new(999);
// first step at which an arrival at |D|<=5.6e-4 is healthy (d<delta excluded at the steps <=31)
static JS: AtomicUsize = AtomicUsize::new(999);
/// list of the bands (true or prolonged lines), distribution over the threads, printed bounds
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let (da, db): (f64, f64) = (a[4].parse().unwrap(), a[5].parse().unwrap());
    let mut xet = 0f64;
    let mut q = Q {
        stop: 2.79e-4,
        gfin: 1.3,
        dfin: 10.,
        dfin5: 8.8,
        dst: 8200.,
        fst: 5900.,
        d41: 4.1,
        d22: 500.,
        rest: 5e-5,
        der: 60.,
        za: 0.3,
        zd: 1e-3,
        nmax: 94,
        nmax1: 57,
        trans: 31,
        rat: 1.15,
        cmax: 20000,
        c0: 6.3,
        reg: 3.6e-5,
        s22: 2e-8,
    };
    for m in a.iter().skip(6) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "k2err" => set_k2(v),
            "stop" => q.stop = v,
            "s22" => q.s22 = v,
            "gfin" => q.gfin = v,
            "dfin" => q.dfin = v,
            "dfin5" => q.dfin5 = v,
            "dst" => q.dst = v,
            "fst" => q.fst = v,
            "d41" => q.d41 = v,
            "d22" => q.d22 = v,
            "rest" => q.rest = v,
            "der" => q.der = v,
            "za" => q.za = v,
            "zd" => q.zd = v,
            "nmax" => q.nmax = v as usize,
            "nmax1" => q.nmax1 = v as usize,
            "trans" => q.trans = v as usize,
            "rat" => q.rat = v,
            "cmax" => q.cmax = v as u64,
            "virt" => xet = v,
            "c0" => q.c0 = v,
            "reg" => q.reg = v,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
    let c = consts();
    let mo = Mo { t: &t, c };
    let td = std::time::Instant::now();
    let l = cover_folds(&mo, hm, nf);
    println!("{} bands, {} undecided, time {:.1} s", l.0.len(), l.2, td.elapsed().as_secs_f64());
    let mut bs: Vec<(S, Fe, f64)> = l.0.into_iter().map(|z| (z.0, z.1, 0.)).collect();
    let dbg = std::env::var("DBG").is_ok();
    // virt=X*: lines prolonged beyond a tip (C5); X*: half-width at the start.  Same construction as for
    // (C9)(3).
    if xet > 0. {
        let mut cp = vec![];
        for (b, fe, _) in &bs {
            let n = (b.r / 1e-9).ceil().max(1.) as usize;
            for i in 0..n {
                let r = up(b.r / n as f64) + 1e-29;
                let d = b.r * ((2 * i + 1) as f64 / n as f64 - 1.);
                cp.push((
                    S { x: b.x.p(D2::n(d)), y: b.y.p(D2::n(d).f(D2::n(b.m))), r, h: up(b.h + 1e-29), ..*b },
                    *fe,
                ))
            }
        }
        let vs = Mutex::new((vec![], vec![]));
        let nx = AtomicUsize::new(0);
        std::thread::scope(|z| {
            for _ in 0..nf {
                z.spawn(|| loop {
                    let i = nx.fetch_add(1, Relaxed);
                    if i >= cp.len() {
                        break;
                    }
                    let mut b = cp[i].0;
                    let fe = match mo.tighten(&mut b) {
                        Ok(Some(z)) => z.0,
                        Ok(None) => continue,
                        Err(_) => {
                            vs.lock().unwrap().1.push((b.x.h, 0));
                            continue;
                        }
                    };
                    let (v, d) = virtual_folds::list_virtual_folds(&mo, &b, &fe, xet);
                    let mut o = vs.lock().unwrap();
                    o.1.extend(d.iter().map(|&j| (b.x.h, j)));
                    o.0.extend(v);
                });
            }
        });
        let (v, d) = vs.into_inner().unwrap();
        println!("virtual folds: {} pairs (band, step), undecided {}", v.len(), d.len());
        bs = v.into_iter().map(|w| (w.s, w.fe, w.side)).collect();
    }
    let step: usize = std::env::var("STEP").map(|s| s.parse().unwrap()).unwrap_or(1);
    let dec: usize = std::env::var("OFFSET").map(|s| s.parse().unwrap()).unwrap_or(0);
    let bd = std::env::var("BAND").ok().map(|s| s.parse::<f64>().unwrap());
    let nx = AtomicUsize::new(0);
    let tot = Mutex::new(St::n());
    let nb = AtomicUsize::new(0);
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| loop {
                let i = dec + step * nx.fetch_add(1, Relaxed);
                if i >= bs.len() {
                    break;
                }
                let (b, fe, side) = bs[i];
                if let Some(v) = bd {
                    if (b.x.h - v).abs() > 2e-10 {
                        continue;
                    }
                }
                nb.fetch_add(1, Relaxed);
                let mut st = St::n();
                match Base::new(&mo, &b, &fe) {
                    None => st.ind.push((b.x.h, b.y.h, 0., 0, 2)),
                    Some(ba) => {
                        for sd in [1f64, -1.] {
                            if side != 0. && sd != side {
                                continue;
                            }
                            block(&mo, &q, &b, &fe, &ba, sd, da, db, &mut st, dbg)
                        }
                    }
                }
                tot.lock().unwrap().merge(st);
            });
        }
    });
    let s = tot.into_inner().unwrap();
    println!(
        "(C6): {} bands x 2 sides, d from {da:e} to {db:e}, {} \
cells, {} exits, {} stops, {} empty parts, undecided \
{}; time {:.1} s",
        nb.load(Relaxed),
        s.cell,
        s.ended,
        s.arr,
        s.part,
        s.ind.len(),
        td.elapsed().as_secs_f64()
    );
    for z in s.ind.iter().take(12) {
        println!("   {z:?}")
    }
    println!(
        "exits: steps {} to {} (d>=2e-8: {}), growth >= {:.4}, \
largest vector/last <= {:.4} (d>=1e-9: {:.4}), |zA-1| \
<= {:.4}",
        s.emin, s.emax, s.emax1, s.gfin, s.dfin, s.dfin5, s.za
    );
    println!(
        "stops: steps {} to {} (d>=2e-8: {}), start/stop <= \
{:.1}, max/stop <= {:.1}, curvature <= {:.5}, old part \
<= {:.2e}, derivative <= {:.3}, slope <= {:.4}, |zA-1| \
(d>=2e-8) <= {:.4}",
        s.smin,
        s.smax,
        s.smax1,
        s.f.iter().cloned().fold(0., f64::max),
        s.dom.iter().cloned().fold(0., f64::max),
        s.kar,
        s.rest,
        s.der,
        s.mar,
        s.zst
    );
    println!(
        "arrivals at |D|<1e-3: first one (d>=2e-8) at step {}, \
(d>=1e-9) earlier vectors, steps>=41: {:.3}; d>=2e-8, \
steps 22 to 40: {:.1}; d>=3e-5: {:.3} (first one at \
step {})",
        s.jd, s.a41, s.a22, s.a3, s.j3
    );
    println!("(6) |zA-1| at every arrival at |D|<1e-3, d>=2e-8: <= {:.4}", s.zar);
    println!(
        "transit at a passage: {} cells, steps <= {}, d <= \
{:.2e}; point not healthy at |D|<1e-3: steps <= {}",
        s.trans, s.tmax, s.tdmax, s.t37
    );
    println!(
        "past, exit+trip: vector <= {:.4}, first <= {:.4}, \
curvature: coefficient of .3^k <= {:.4}",
        s.xq, s.xf, s.xo
    );
    print!("past, stops: vector k steps before / present:");
    for k in 1..48 {
        print!(" {k}:{:.3}", s.q[k])
    }
    println!();
    print!("past, stops: curvature older than k / .3^k:");
    for k in 0..48 {
        print!(" {k}:{:.3e}", s.o[k] / 0.3f64.powi(k as i32))
    }
    println!();
    println!("d<=2e-8: growth >= 1.3 possible at step {} at the earliest", JX.load(Relaxed));
    println!("first healthy arrival at |D|<=5.6e-4: step {}", JS.load(Relaxed));
    print!("stops, start/stop by step:");
    for k in 0..100 {
        if s.f[k] > 0. {
            print!(" {k}:{:.3}", s.f[k])
        }
    }
    println!();
    let mut r = s.reg;
    r.sort_by(|a, b| (a.2, a.0).partial_cmp(&(b.2, b.0)).unwrap());
    let mut g: Vec<(usize, f64, f64, f64, usize, f64)> = vec![];
    for z in r {
        if let Some(l) = g.last_mut() {
            if l.0 == z.2 && z.0 - l.2 < 1e-3 {
                l.2 = z.0;
                l.3 = l.3.max(z.3);
                l.4 += 1;
                l.5 = l.5.max(z.1);
                continue;
            }
        }
        g.push((z.2, z.0, z.0, z.3, 1, z.1));
    }
    println!("regions (vector less than 32 steps before > 1.34): {}", g.len());
    for z in g.iter().take(20) {
        println!(
            "   step {} x from {:.8} to {:.8}, ratio <= {:.1}, d <= \
{:.2e}, {} cells",
            z.0, z.1, z.2, z.3, z.5, z.4
        )
    }
}
/// one band and one side: cuts [da,db] into cells of distances and follows each of them to the end of its block
fn block(mo: &Mo, q: &Q, b: &S, fe0: &Fe, ba: &Base, sd: f64, da: f64, db: f64, st: &mut St, dbg: bool) {
    let c = &mo.c;
    let mut p = vec![];
    let mut s = da;
    while s < db {
        let mut e = (s * q.rat).min(db);
        for x in [1e-9, q.s22, DEL, 3e-5] {
            if s < x && e > x {
                e = x
            }
        }
        p.push((s, e, fe0.k));
        s = e
    }
    let cells0 = st.cell;
    'c: while let Some((sa, sb, kk)) = p.pop() {
        st.cell += 1;
        let too_many = st.cell - cells0 > q.cmax;
        let fe = Fe { k: kk, ..*fe0 };
        let mut lim = (24. - 2.6 * sb.ln()) as usize;
        lim = lim.min(q.nmax + 20);
        let mut reason;
        let mut jj = 0;
        'n: loop {
            let br = ba.leaf_arc(mo, &fe, sd * sb, lim, false);
            let s = if sd > 0. { iv(sa, sb) } else { iv(-sb, -sa) };
            let sz = iv(sa, sb);
            let y2 = fe.k + fe.k1 * s + sym(k2());
            let m0 = fe.m + (fe.k + fe.k1 * s * pt(0.5) + sym(k2())) * s;
            let one = pt(1.) + m0.sq();
            let mut o: Vec<Pc> = (0..br.len()).map(|j| ba.at_cell(mo, &br, sd * sa, sd * sb, j)).collect();
            if let Some(n) = o.iter().position(|z| z.is_empty) {
                o.truncate(n + 1);
            }
            let mut v: Vec<V> =
                vec![V { dx: pt(1.), ddx: Z0, e: None, n2: one, rec: Z0, det: y2, tr: Z0, dl: Z0, old: y2.mag() }];
            reason = 3u8;
            // dl_j=(ln|v_{j+1}|-ln|v_j|)'=a_j|v_j|, a_j derivative of ln|DF t| by length;
            // T_j=rec'-3(ln|v_j|)'rec: T_{j+1}=-.3T_j-.756dx_j^2dx_{j-1}det_j/|v_j|^2-3dl_j rec_{j+1}
            let dlf = |x: I, vx: I, vy: I, n2: I, det: I| -> I {
                let n1 = n2.sqrt();
                let (u, w) = (vx / n1, vy / n1);
                let k = det / (n1 * n2);
                let gx = w - c.a28 * x * u;
                let gy = c.b * u;
                (gx * (k * (c.a28 * x * w + u) - c.a28 * u.sq()) - gy * (c.b * k * w)) / (gx.sq() + gy.sq()) * n1
            };
            v[0].dl = dlf(o[0].x, pt(1.), m0, one, y2);
            let q756 = q756();
            for j in 1..o.len() {
                jj = j;
                let k = &o[j];
                if k.is_empty {
                    st.part += 1;
                    continue 'c;
                }
                let h = &br[j];
                let av = ba.tail[j] + s * h.a.d;
                let dx = h.w * av;
                let ddx = h.w * (h.l * av + h.a.d);
                let ta = ba.tail[j] / h.a.d;
                let e =
                    if dx.mig() > 0. && (s + ta).mig() > 0. { Some((h.l + pt(1.) / (s + ta), ta)) } else { None };
                let w = v[j - 1];
                // e_j-e_{j-1}, without subtracting the terms 1/s
                let de = match (e, w.e) {
                    (Some(x), Some(y)) => Some(h.r + (y.1 - x.1) / ((s + x.1) * (s + y.1))),
                    _ => None,
                };
                let n2 = dx.sq() + c.b.sq() * w.dx.sq();
                if n2.lo <= 0. {
                    reason = 1;
                    break;
                }
                let rec = c.c084 * w.dx.sq() * w.dx - c.b * w.rec;
                let det = c.c084 * w.dx.sq() * w.dx - c.b * w.det;
                let wm = if j > 1 { v[j - 2].dx } else { m0 / c.b };
                let tr = -(c.b * w.tr) - q756 * w.dx.sq() * wm * w.det / w.n2 - pt(3.) * w.dl * rec;
                let dl = if k.x.w() < 0.1 { dlf(k.x, dx, c.b * w.dx, n2, det) } else { Z0 };
                v.push(V { dx, ddx, e, n2, rec, det, tr, dl, old: up(up(w.old * 0.3) * (1. + 1e-15)) });
                let u = v[j];
                let n1 = n2.sqrt();
                let n3 = n1 * n2;
                // derivative of ln|v_j|: weighted mean of ddx/dx at the steps j and j-1
                let p1 = (c.b.sq() * w.dx.sq() / n2).meet(iv(0., 1.)).unwrap_or(iv(0., 1.));
                let lnv = || -> I {
                    let g = (dx * ddx + c.b.sq() * w.dx * w.ddx) / n2;
                    match (e, de) {
                        (Some(x), Some(d)) => {
                            let z = x.0 - p1 * d;
                            z.meet(g).unwrap_or(z)
                        }
                        _ => g,
                    }
                };
                let kap = || -> (f64, f64, f64) {
                    let r = (pt(u.old) / n3).hi;
                    let kr = u.rec / n3;
                    let dk = tr / (n2.sq());
                    let kt = up(kr.mag() + r);
                    if dk.mag() <= q.der && r <= q.rest {
                        return (kt, r, dk.mag());
                    }
                    // otherwise: the steps older than 19 go into the old part, as in the program for (C4)
                    if j < 20 {
                        return (kt, r, dk.mag());
                    }
                    let i0 = j - 19;
                    let mut p3 = 1f64;
                    for _ in 0..19 {
                        p3 = up(p3 * 0.3)
                    }
                    let r19 = up(p3 * (pt(up(v[i0].rec.mag() + v[i0].old)) / n3).hi);
                    let (mut rc, mut t) = (Z0, Z0);
                    for i in i0 + 1..=j {
                        let w = v[i - 1];
                        let wm = if i > 1 { v[i - 2].dx } else { m0 / c.b };
                        rc = c.c084 * w.dx.sq() * w.dx - c.b * rc;
                        t = -(c.b * t) - q756 * w.dx.sq() * wm * w.det / w.n2 - pt(3.) * w.dl * rc;
                    }
                    (kt, r19, (t / (n2.sq())).mag())
                };
                let ratio = |i: usize| -> f64 { (v[i].n2 / n2).sqrt().hi };
                if sb <= DEL && (v[0].n2 / n2).sqrt().lo <= 1. / 1.3 {
                    JX.fetch_min(j, Relaxed);
                }
                let dom = || -> f64 { (0..j).map(|i| ratio(i)).fold(0., f64::max) };
                let za = || -> f64 {
                    let g = match (e, de) {
                        (Some(x), Some(d)) => s * (h.l - p1 * d - m0 * y2 / one) + pt(1.) - x.1 / (s + x.1),
                        _ => s * (lnv() - m0 * y2 / one),
                    };
                    (g / one.sqrt() - pt(1.)).mag()
                };
                // a passage is possible
                if k.x.mig() <= 0.12 && k.mu.mig() <= 0.25 && !k.steep {
                    let mut sg = sigc(c, &o, j);
                    if sg.map(|z| z.w() > 1e-4).unwrap_or(true) {
                        if let Some(z) = sigb(mo, k.x, k.y) {
                            sg = Some(match sg {
                                Some(y) if y.w() < z.w() => y,
                                _ => z,
                            })
                        }
                    }
                    let (sg, su) = match sg {
                        Some(z) => (z, true),
                        None => (iv(0.27, 0.46), false),
                    };
                    if !(su && ordinary(sg)) {
                        let sg2 = match sg.meet(iv(0.27, 0.46)) {
                            Some(z) => z,
                            None => sg,
                        };
                        let d = (k.mu - c.b * sg2) / c.a28 - k.x;
                        // (iii): the old part and the derivative are only required at the stops
                        if d.mig() <= 1e-3 {
                            let (kt, re, de) = kap();
                            let dm = dom();
                            let hk = (0..j).all(|i| ratio(i) <= gk(j - i))
                                && (ratio(0) <= 1. || j >= 22 && ratio(0) <= 1e4);
                            let healthy5 = k.mu.mag() <= 0.25 && kt <= 0.25 && hk;
                            let healthy = healthy5 && re <= q.rest && de <= q.der;
                            let certain = su
                                && surely_fold(sg)
                                && d.mag() < q.stop
                                && k.x.mag() <= 0.12
                                && k.mu.mag() <= 0.25;
                            if dbg {
                                println!(
                                    "   j={j} s {sa:.4e} {sb:.4e} D {:.4e} {:.4e} healthy \
{healthy} certain {certain} kt {kt:.4} re {re:.2e} de \
{de:.2e} dom {dm:.4} f {:.4} mu {:.4} {:.4} sg {:.5} \
{:.5}",
                                    d.lo,
                                    d.hi,
                                    ratio(0),
                                    k.mu.lo,
                                    k.mu.hi,
                                    sg.lo,
                                    sg.hi
                                )
                            }
                            if !healthy5 {
                                if j > 37 {
                                    reason = 11;
                                    break;
                                }
                                st.t37 = st.t37.max(j)
                            }
                            // requirements of (1) and (5)
                            if sb > DEL {
                                if j < 22 {
                                    reason = 5;
                                    break;
                                }
                                if d.mig() <= 3.2e-4 && !healthy {
                                    reason = 6;
                                    break;
                                }
                                if d.mig() <= q.zd && za() > q.za {
                                    reason = 13;
                                    break;
                                }
                            }
                            if sa >= 1e-9 {
                                if j >= 41 && (!healthy5 || dm > q.d41) {
                                    reason = 7;
                                    break;
                                }
                                if sa >= DEL && (!healthy5 || dm > q.d22) {
                                    reason = 7;
                                    break;
                                }
                                if sa >= 3e-5 && (!healthy5 || dm > q.d41) {
                                    reason = 7;
                                    break;
                                }
                            }
                            if sa >= 1e-9 {
                                if j >= 41 {
                                    st.a41 = st.a41.max(dm)
                                } else if sa >= DEL && sa < 3e-5 {
                                    st.a22 = st.a22.max(dm)
                                }
                                if sa >= 3e-5 {
                                    st.a3 = st.a3.max(dm);
                                    st.j3 = st.j3.min(j)
                                }
                            }
                            if sa >= DEL {
                                st.jd = st.jd.min(j);
                                if d.mig() <= 3.2e-4 {
                                    st.zst = st.zst.max(za())
                                }
                                st.zar = st.zar.max(za())
                            }
                            // bounds that (C4) assumes at the healthy points: vector k steps before <= present,
                            // curvature older than k steps <= c0 .3^k (+reg if k>=9), k<=19
                            if (healthy && d.mig() <= 3.2e-4)
                                || (healthy5 && (sa >= DEL || j > 31) && d.mig() <= 5.6e-4)
                            {
                                JS.fetch_min(j, Relaxed);
                                let mut p3 = 1f64;
                                let mut ok = true;
                                for kk in 0..=j.min(19) {
                                    let i = j - kk;
                                    if kk > 0 && ratio(i) > 1. {
                                        ok = false
                                    }
                                    let o = up(p3 * (pt(up(v[i].rec.mag() + v[i].old)) / n3).hi);
                                    let mut b = dn(q.c0 * dn(p3 * (1. - 1e-13)));
                                    if kk >= 9 {
                                        b = dn(b + q.reg)
                                    }
                                    if o > b {
                                        ok = false
                                    }
                                    p3 = up(p3 * 0.3)
                                }
                                if !ok {
                                    reason = 12;
                                    break;
                                }
                            }
                            // stop (s22: no stop before step 32 for d<delta, because of the virtual folds, see
                            // (C5)(2))
                            if certain
                                && healthy
                                && j >= 22
                                && dm <= q.dst
                                && ratio(0) <= q.fst
                                && !(j <= q.trans && sb <= q.s22)
                            {
                                st.arr += 1;
                                st.smin = st.smin.min(j);
                                st.smax = st.smax.max(j);
                                if sa >= DEL {
                                    st.smax1 = st.smax1.max(j);
                                    if j > q.nmax1 {
                                        reason = 8;
                                        break;
                                    }
                                }
                                st.f[j] = st.f[j].max(ratio(0));
                                st.dom[j] = st.dom[j].max(dm);
                                st.kar = st.kar.max(kt);
                                st.rest = st.rest.max(re);
                                st.der = st.der.max(de);
                                st.mar = st.mar.max(k.mu.mag());
                                let mut rg = 0f64;
                                let mut p3 = 1f64;
                                for kk in 0..=j.min(59) {
                                    let i = j - kk;
                                    if kk > 0 {
                                        st.q[kk] = st.q[kk].max(ratio(i));
                                        if kk < 32 {
                                            rg = rg.max(ratio(i))
                                        }
                                    }
                                    st.o[kk] = st.o[kk].max(up(p3 * (pt(up(v[i].rec.mag() + v[i].old)) / n3).hi));
                                    p3 = up(p3 * 0.3)
                                }
                                if rg > 1.34 {
                                    st.reg.push((b.x.h, sb, j, rg))
                                }
                                continue 'c;
                            }
                            // healthy arrival without a stop
                            if (healthy && d.mig() <= 3.2e-4)
                                || (healthy5 && (sa >= DEL || j > 31) && d.mig() <= 5.6e-4)
                            {
                                let mut p3 = 1f64;
                                for kk in 0..=j.min(59) {
                                    let i = j - kk;
                                    if kk > 0 {
                                        st.q[kk] = st.q[kk].max(ratio(i))
                                    }
                                    st.o[kk] = st.o[kk].max(up(p3 * (pt(up(v[i].rec.mag() + v[i].old)) / n3).hi));
                                    p3 = up(p3 * 0.3)
                                }
                            }
                            if d.mig() < q.stop {
                                if certain {
                                    if j <= q.trans && sb <= DEL && d.mig() > 0. {
                                        st.trans += 1;
                                        st.tmax = st.tmax.max(j);
                                        st.tdmax = st.tdmax.max(sb)
                                    } else {
                                        reason = 9;
                                        break;
                                    }
                                } else if d.mig() == 0. || !healthy && (j > q.trans || sb > DEL) {
                                    reason = 10;
                                    break;
                                } else if !healthy {
                                    st.trans += 1;
                                    st.tmax = st.tmax.max(j);
                                    st.tdmax = st.tdmax.max(sb)
                                }
                            }
                        }
                    }
                }
                // exit
                if !k.zz && k.cone.0 < k.mu.lo && k.mu.hi < k.cone.1 {
                    let (mut km, mut rm) = (f64::MAX, f64::MAX);
                    mo.t.for_cells(k.x, k.y, |z| {
                        km = km.min(z.kap);
                        rm = rm.min(z.r)
                    });
                    let g = dn(1. / ratio(0));
                    let dm = dom();
                    if g >= q.gfin && dm <= if sa >= 1e-9 { q.dfin5 } else { q.dfin } {
                        let (kt, _, _) = kap();
                        let zz = za();
                        let om = (0..=j)
                            .map(|i| (pt(up(v[i].rec.mag() + v[i].old)) / (n3 * pt(rm) * pt(rm) * pt(rm))).hi)
                            .fold(0., f64::max);
                        if kt <= km && zz <= q.za && up(dm / rm) <= 1. && om <= q.c0 {
                            if j > if sa >= DEL { q.nmax1 } else { q.nmax } {
                                reason = 8;
                                break;
                            }
                            st.ended += 1;
                            st.emin = st.emin.min(j);
                            st.emax = st.emax.max(j);
                            if sa >= DEL {
                                st.emax1 = st.emax1.max(j)
                            }
                            st.gfin = st.gfin.min(g);
                            if sa >= 1e-9 {
                                st.dfin5 = st.dfin5.max(dm)
                            } else {
                                st.dfin = st.dfin.max(dm)
                            }
                            st.za = st.za.max(zz);
                            st.xq = st.xq.max(up(dm / rm));
                            st.xf = st.xf.max(up(ratio(0) / rm));
                            for i in 0..=j {
                                st.xo = st
                                    .xo
                                    .max((pt(up(v[i].rec.mag() + v[i].old)) / (n3 * pt(rm) * pt(rm) * pt(rm))).hi)
                            }
                            continue 'c;
                        }
                    }
                }
            }
            if reason == 3 && br.len() == lim + 1 && lim < q.nmax + 20 {
                lim = (lim + 20).min(q.nmax + 20);
                continue 'n;
            }
            break;
        }
        let rk = kk.w() / 2.5;
        let rs = sb / sa - 1.;
        if too_many || rs < 1e-7 && rk < 1e-6 {
            st.ind.push((b.x.h, b.y.h, sd * sb, jj, reason));
            if too_many || st.ind.len() > 3 {
                return;
            }
            continue;
        }
        if rk > rs * 1.5 && rk > 1e-6 {
            let m = kk.mid();
            p.push((sa, sb, iv(kk.lo, m)));
            p.push((sa, sb, iv(m, kk.hi)))
        } else {
            let m = (sa * sb).sqrt();
            p.push((sa, m, kk));
            p.push((m, sb, kk))
        }
    }
}
