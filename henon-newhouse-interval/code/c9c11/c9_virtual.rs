// Fact (C9)(3): the same as c9.rs for the prolonged lines.
//
// STATEMENT. For an extended line, z=s g(s)>=4e-3 at every arrival at |D|<d0 before the first stop, for all s>=s0 (the
// article uses s0=1.19e-6), and s_j=0. The program also bounds the second and third derivatives of the prolonged curve
// up to the distance 7.3e-4 from the tip, and sigma(E), |x|, |m| at the virtual folds.
//
// METHOD. The cells [sa,sb] of [s0,3e-4] are followed from the fold (fold_arc.rs), and alone when the image of the arc
// turns back. A cell ends when z is certainly large enough, at a stop, or after an exit from Z that is stretched enough
// ((C2), then (C3)). The largest s with a small z at step j gives s_j, and (2) is checked on the arc [0,s_j].
//
// ERROR TERMS. engine.rs and fold_arc.rs; the rest K2 of the second derivative is treated separately in part (2).
//
// The virtual folds are listed by virtual_folds.rs, starting from the bands of the list and then from the virtual folds
// themselves.
//
// USAGE.  c9_virtual table.bin hmax threads virt=X* s0=1.19e-6 zmin=4e-3
//         X*: least half-width; with virt=0 the program computes (C9)(1),(2) like c9.rs. real=1 adds the true lines.
//         k2err=2.0e-4: (C6)(8), model curves: larger bound for the rest of the second derivative (default 6.5e-5).
//         Environment: STEP, OFFSET, BAND, DBG, DBGV and DBGF (details on the virtual folds).
// OUTPUT. "undecided 0" twice (list of virtual folds, then cells), and "0 triples s_j>0".
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
mod engine;
mod fold_arc;
mod virtual_folds;
use engine::*;
use fold_arc::*;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
#[derive(Clone, Copy)]
struct Q {
    zmin: f64,
    d0: f64,
    stop: f64,
    s0: f64,
    eta: f64,
    tot: f64,
    l: f64,
    rat: f64,
}
struct Res {
    ind: Vec<(f64, f64, f64, usize, u8)>,
    cell: u64,
    alone: u64,
    arr: u64,
    nj: u64,
    smax: f64,
    jmin: usize,
    jmax: usize,
    reta: f64,
    rtot: f64,
    lc: f64,
    li: f64,
    step_max: usize,
    fails: Vec<(f64, f64, f64, usize, f64)>,
}
/// list of the bands and of the virtual folds, part (1) on cells of distances, part (2) for each s_j>0, output
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let mut xet = 0f64;
    let mut real = 0f64;
    let mut q = Q {
        zmin: 1.084e-3,
        d0: 3e-4,
        stop: 2.54e-4,
        s0: 3.5e-8,
        eta: 0.012,
        tot: 0.06,
        l: 3.7 * 1.153e-4,
        rat: 1.004,
    };
    for m in a.iter().skip(4) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "k2err" => set_k2(v),
            "zmin" => q.zmin = v,
            "d0" => q.d0 = v,
            "stop" => q.stop = v,
            "s0" => q.s0 = v,
            "eta" => q.eta = v,
            "tot" => q.tot = v,
            "l" => q.l = v,
            "rat" => q.rat = v,
            "virt" => xet = v,
            "real" => real = v,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
    let c = consts();
    let mo = Mo { t: &t, c };
    let td = std::time::Instant::now();
    let l = cover_folds(&mo, hm, nf);
    let mut bs = vec![];
    for (b, fe, sg) in &l.0 {
        let n = (b.r / 1e-9).ceil().max(1.) as usize;
        for i in 0..n {
            let r = up(b.r / n as f64) + 1e-29;
            let d = b.r * ((2 * i + 1) as f64 / n as f64 - 1.);
            bs.push((
                S { x: b.x.p(D2::n(d)), y: b.y.p(D2::n(d).f(D2::n(b.m))), r, h: up(b.h + 1e-29), ..*b },
                *fe,
                *sg,
            ))
        }
    }
    println!(
        "{} bands, {} undecided, {} after cutting in length, time {:.1} s",
        l.0.len(),
        l.2,
        bs.len(),
        td.elapsed().as_secs_f64()
    );
    // mode virt=X*: (C9)(3), virtual folds that come from the bands (and from the virtual folds
    // themselves)
    let nv = bs.len();
    let mut sides = vec![0f64; nv];
    let mut dists: Vec<f64> = vec![];
    if xet > 0. {
        let vs = Mutex::new((vec![], vec![]));
        let nx = AtomicUsize::new(0);
        let bb = &bs;
        let mr = &mo;
        std::thread::scope(|z| {
            for _ in 0..nf {
                z.spawn(|| loop {
                    let i = nx.fetch_add(1, Relaxed);
                    if i >= bb.len() {
                        break;
                    }
                    let mut b = bb[i].0;
                    let fe = match mr.tighten(&mut b) {
                        Ok(Some(z)) => z.0,
                        Ok(None) => continue,
                        Err(_) => {
                            vs.lock().unwrap().1.push((b.x.h, 0, 0));
                            continue;
                        }
                    };
                    let mut p = vec![(b, fe, 0)];
                    while let Some((b, fe, g)) = p.pop() {
                        let (v, d) = virtual_folds::list_virtual_folds(mr, &b, &fe, xet);
                        for w in &v {
                            if g < 4 {
                                p.push((w.s, w.fe, g + 1))
                            }
                        }
                        let mut o = vs.lock().unwrap();
                        o.1.extend(d.iter().map(|&j| (b.x.h, j, g)));
                        o.0.extend(v.into_iter().map(|w| (w, g)));
                    }
                });
            }
        });
        // sigma(E)=(m-2.8x)/0.3 at the zero of D
        let (v, d) = vs.into_inner().unwrap();
        let sv = |w: &virtual_folds::V| (w.fe.m - c.a28 * (w.s.x.i() + sym(w.s.r))) / c.b;
        println!(
            "virtual folds: {} pairs (band, step), steps {} to {}, \
of which {} come from a virtual fold; undecided {} \
{:?}; tip at >= {:.3e}; |y''| <= {:.4} and |y'''| <= \
{:.4} on the prolonged curve, up to 7.3e-4 from the \
tip; at the virtual folds sigma(E) in [{:.4},{:.4}], \
|x| <= {:.4}, |m| <= {:.4}; time {:.1} s",
            v.len(),
            v.iter().map(|z| z.0.j).min().unwrap_or(0),
            v.iter().map(|z| z.0.j).max().unwrap_or(0),
            v.iter().filter(|z| z.1 > 0).count(),
            d.len(),
            &d[..d.len().min(6)],
            v.iter().map(|z| z.0.dist).fold(9., f64::min),
            up(v.iter().map(|z| z.0.fe.k.mag()).fold(0., f64::max) + 5e-5),
            up(v.iter().map(|z| z.0.fe.k1.mag()).fold(0., f64::max) + 5e-5),
            dn(v.iter().map(|z| sv(&z.0).lo).fold(9., f64::min) - 5e-5),
            up(v.iter().map(|z| sv(&z.0).hi).fold(0., f64::max) + 5e-5),
            up(v.iter().map(|z| (z.0.s.x.i() + sym(z.0.s.r)).mag()).fold(0., f64::max) + 5e-5),
            up(v.iter().map(|z| z.0.fe.m.mag()).fold(0., f64::max) + 5e-5),
            td.elapsed().as_secs_f64()
        );
        bs.clear();
        sides.clear();
        for (w, _) in v {
            bs.push((w.s, w.fe, iv(0.27, 0.46)));
            sides.push(w.side);
            dists.push(w.dist);
        }
    }
    let step: usize = std::env::var("STEP").map(|s| s.parse().unwrap()).unwrap_or(1);
    let dec: usize = std::env::var("OFFSET").map(|s| s.parse().unwrap()).unwrap_or(0);
    let bd = std::env::var("BAND").ok().map(|s| s.parse::<f64>().unwrap());
    let nx = AtomicUsize::new(0);
    let tot = Mutex::new(Res {
        ind: vec![],
        cell: 0,
        alone: 0,
        arr: 0,
        nj: 0,
        smax: 0.,
        jmin: 999,
        jmax: 0,
        reta: 0.,
        rtot: 0.,
        lc: 0.,
        li: 0.,
        step_max: 0,
        fails: vec![],
    });
    let nb = AtomicUsize::new(0);
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| loop {
                let i = dec + step * nx.fetch_add(1, Relaxed);
                if i >= bs.len() {
                    break;
                }
                let (b0, _, _) = bs[i];
                if let Some(v) = bd {
                    if (b0.x.h - v).abs() > 2e-10 {
                        continue;
                    }
                }
                let mut b = b0;
                let fe = if xet > 0. {
                    bs[i].1
                } else {
                    match mo.tighten(&mut b) {
                        Ok(Some(z)) => z.0,
                        Ok(None) => continue,
                        Err(_) => {
                            tot.lock().unwrap().ind.push((b0.x.h, 0., 0., 0, 1));
                            continue;
                        }
                    }
                };
                nb.fetch_add(1, Relaxed);
                let ba = match Base::new(&mo, &b, &fe) {
                    Some(z) => z,
                    None => {
                        tot.lock().unwrap().ind.push((b.x.h, b.y.h, 0., 0, 2));
                        continue;
                    }
                };
                for sd in [1f64, -1.] {
                    if xet > 0. && sd != sides[i] {
                        continue;
                    }
                    let mut sj = [0f64; 120];
                    let mut p = vec![];
                    let mut s = if xet > 0. && real > 0. { q.s0.max(dists[i]) } else { q.s0 };
                    while s < q.d0 {
                        let e = (s * 1.3).min(q.d0);
                        p.push((s, e, *&fe.k));
                        s = e
                    }
                    let (mut cell, mut arr, mut pm) = (0u64, 0u64, 0usize);
                    let mut ind = vec![];
                    let mut alone = 0u64;
                    'c: while let Some((sa, sb, kk)) = p.pop() {
                        cell += 1;
                        let fe = Fe { k: kk, ..fe };
                        let last_cut = sb / sa < q.rat;
                        let br = ba.leaf_arc(&mo, &fe, sd * sb, 92, false);
                        let mut o: Vec<Pc> = vec![];
                        let mut j = 1;
                        let mut reason = 3u8;
                        let mut hits: Vec<usize> = vec![];
                        loop {
                            while o.len() < br.len() {
                                let k = o.len();
                                o.push(ba.at_cell(&mo, &br, sd * sa, sd * sb, k));
                            }
                            if j >= br.len() {
                                break;
                            }
                            let k = &o[j];
                            if k.is_empty {
                                continue 'c;
                            }
                            // an arrival near a fold is possible
                            if k.x.mig() <= 0.12 && k.mu.mig() <= 0.25 && !k.steep {
                                let mut sg = sigc(&mo.c, &o, j);
                                if sg.map(|z| z.w() > 1e-4).unwrap_or(true) {
                                    if let Some(z) = sigb(&mo, k.x, k.y) {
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
                                    let sg = match sg.meet(iv(0.27, 0.46)) {
                                        Some(z) => z,
                                        None => sg,
                                    };
                                    let d = (k.mu - mo.c.b * sg) / mo.c.a28 - k.x;
                                    if d.mig() <= q.d0 * 1.067 {
                                        if std::env::var("DBG").is_ok() {
                                            println!(
                                                "   j={j} z {:.3e} {:.3e} D={:.3e} {:.3e} sg {:.6} \
{:.6} su {su} s {sa:e} {sb:e} mu {:.5} {:.5}",
                                                k.z.lo, k.z.hi, d.lo, d.hi, sg.lo, sg.hi, k.mu.lo, k.mu.hi
                                            )
                                        }
                                        if k.z.lo < q.zmin {
                                            let sharp = k.z.hi < 1.3 * k.z.lo;
                                            if !(last_cut && j >= 20 && sharp || sb / sa < 1.000001) {
                                                reason = if j >= 20 && last_cut { 4 } else { 0 };
                                                break;
                                            }
                                            hits.push(j)
                                        } else {
                                            arr += 1
                                        }
                                    }
                                    // stop; or a healthy point of Z at |D|<1e-3, (C6)(5), stretched enough: by
                                    // (C3)(1), then (C2), z is larger at every later arrival before the stop
                                    if su
                                        && surely_fold(sg)
                                        && (d.mag() < q.stop || d.mag() < 1e-3 && k.z.lo * 2.38 >= q.zmin)
                                        && k.mu.mag() <= 0.25
                                        && k.x.mag() <= 0.12
                                    {
                                        pm = pm.max(j);
                                        reason = 9;
                                        break;
                                    }
                                }
                            }
                            // exit from Z in the cone, stretched enough: by (C2), then (C3), the vector grows until
                            // the next arrival
                            if !k.zz && k.cone.0 < k.mu.lo && k.mu.hi < k.cone.1 && k.z.lo * 1.83 >= q.zmin {
                                pm = pm.max(j);
                                reason = 9;
                                break;
                            }
                            // arrival in Z after a trip in the cone, stretched enough: healthy by (C2), then
                            // (C3)(1)
                            if j > 1 && k.z.lo * 1.83 >= q.zmin && k.x.mag() <= 0.2 && {
                                let p = &o[j - 1];
                                !p.zz && p.cone.0 < p.mu.lo && p.mu.hi < p.cone.1
                            } {
                                pm = pm.max(j);
                                reason = 9;
                                break;
                            }
                            j += 1
                        }
                        if reason == 9 {
                            for j in hits {
                                sj[j] = sj[j].max(sb)
                            }
                            continue;
                        }
                        if reason >= 3 && (last_cut || hits.len() == 0) {
                            let mut i = 0;
                            for k in 1..o.len() {
                                if o[k].z.lo > 0.
                                    && o[k].z.hi < 1.05 * o[k].z.lo
                                    && o[k].x.w() < 1e-4
                                    && (i == 0 || o[k].z.lo >= o[i].z.lo)
                                {
                                    i = k
                                }
                            }
                            if i > 0 {
                                let mut p3 = 1f64;
                                for _ in 0..i {
                                    p3 = up(p3 * 0.3)
                                }
                                let er = up(up(p3 * sb) / dn(br[i].w.mig() * o[i].z.lo));
                                let tl = if i >= 20 { tloc(&mo.c, &o, i).map(|t| (t, er)) } else { None };
                                if let Ok(l) = follow_cell(&mo, &o[i], tl, 70, (q.zmin, q.d0, q.stop)) {
                                    if l.is_empty()
                                        || l.iter().all(|k| i + k >= 20) && sb / sa < 1.000003 && kk.w() <= 2e-3
                                    {
                                        for j in hits.iter().cloned().chain(l.iter().map(|k| i + k)) {
                                            sj[j] = sj[j].max(sb)
                                        }
                                        alone += 1;
                                        continue;
                                    }
                                }
                            }
                        }
                        let wide = (kk.w() + 2. * K1 * sb / 3.) / 2.4;
                        if kk.w() > 1e-3 && sb / sa - 1. < wide && (reason == 0 && j < 20 || reason >= 3) {
                            let m = kk.mid();
                            p.push((sa, sb, iv(kk.lo, m)));
                            p.push((sa, sb, iv(m, kk.hi)));
                            continue;
                        }
                        if sb / sa < 1.000002 {
                            if std::env::var("DBG").is_ok() {
                                println!("s={sb:e} reason {reason} j={j} steps {}", br.len());
                                for j in 0..o.len() {
                                    let k = &o[j];
                                    println!(
                                        "  {j} x {:.5} a {:.1e} | z {:.2e} {:.2e} mu {:.3} \
{:.3} zz {} arc {} hull {:.1e} W {:.2e} {:.2e}",
                                        k.x.mid(),
                                        k.x.w(),
                                        k.z.lo,
                                        k.z.hi,
                                        k.mu.lo,
                                        k.mu.hi,
                                        k.zz,
                                        k.arc.is_some(),
                                        br[j].x.w(),
                                        br[j].w.lo,
                                        br[j].w.hi
                                    )
                                }
                            }
                            ind.push((b.x.h, b.y.h, sd * sb, j, reason));
                            if ind.len() > 1 {
                                break;
                            }
                            continue;
                        }
                        let m = (sa * sb).sqrt();
                        p.push((sa, m, kk));
                        p.push((m, sb, kk));
                    }
                    // part (2)
                    let mut fails = vec![];
                    let (mut lc, mut li) = (0f64, 0f64);
                    let (mut re, mut rt, mut nj, mut sm, mut j0, mut j1) =
                        (0f64, 0f64, 0u64, 0f64, 999usize, 0usize);
                    // image of [s,e]
                    for j in 1..120 {
                        let s = sj[j];
                        if s == 0. {
                            continue;
                        }
                        nj += 1;
                        sm = sm.max(s);
                        j0 = j0.min(j);
                        j1 = j1.max(j);
                        let mut e = s * 1.2;
                        let mut ok = false;
                        for _ in 0..40 {
                            let br = ba.leaf_arc(&mo, &fe, sd * e, j, true);
                            if br.len() <= j {
                                break;
                            }
                            let h = &br[j];
                            let wa = (h.w * h.a.d).abs();
                            let lg = (pt(e).sq() - pt(s).sq()) * pt(0.5) * wa;
                            if lg.lo < q.l {
                                e *= 1.15;
                                if e > 3.2e-4 {
                                    break;
                                }
                                continue;
                            }
                            // h'=l+(ln A)' on [0,e], A=mean of a'; the rest K2 is treated separately
                            let amin = h.a.d.mig();
                            if amin <= 0. || wa.lo <= 0. {
                                break;
                            }
                            let cc = up(h.l.mag() + up(up(h.a.e.mag() / amin) * 0.5));
                            let w = 1.153e-4;
                            let rr = up(up(2. * k2() / amin) * 1.01);
                            let k1 = up(cc * up((2. * w / wa.lo).sqrt()));
                            let lt = (pt(e).sq() * pt(0.5) * wa).hi + up(e * (h.w * ba.tail[j]).mag());
                            let kt = up(cc * up((2. * lt / wa.lo).sqrt()) + rr);
                            let sc = ba.tail[j].mag() / amin * 2. / 6e-5;
                            let gf = 6e-5;
                            lc = lc.max(sc);
                            li = li.max((h.w * pt(sc).sq() * h.a.d + h.w * ba.tail[j] * pt(sc)).mag());
                            re = re.max(k1 / q.eta);
                            rt = rt.max(kt / q.tot);
                            ok = k1 <= q.eta && kt <= q.tot && rr + gf <= 1.2e-4;
                            if !ok && std::env::var("DBG").is_ok() {
                                for i in j.saturating_sub(8)..=j {
                                    println!(
                                        "    {i} l {:.3e} {:.3e} W {:.3e} {:.3e} x {:.6} a \
{:.1e} tau {:.3} {:.3} a.d {:.4} {:.4}",
                                        br[i].l.lo,
                                        br[i].l.hi,
                                        br[i].w.lo,
                                        br[i].w.hi,
                                        br[i].x.mid(),
                                        br[i].x.w(),
                                        br[i].tau.lo,
                                        br[i].tau.hi,
                                        br[i].a.d.lo,
                                        br[i].a.d.hi
                                    )
                                }
                                println!(
                                    "(2) j={j} s={s:e} e={e:e} k1 {k1:e} kt {kt:e} rr \
{rr:e} gf {gf:e} l {:?} ae {:?} wa {:?} amin {amin}",
                                    h.l, h.a.e, wa
                                )
                            }
                            break;
                        }
                        if xet > 0. {
                            println!("   s_j>0 at the virtual fold x' {:.12} step {j} s {s:e}", b.x.h)
                        }
                        if !ok {
                            fails.push((b.x.h, b.y.h, sd, j, s))
                        }
                    }
                    let mut o = tot.lock().unwrap();
                    o.ind.extend(ind);
                    o.cell += cell;
                    o.alone += alone;
                    o.arr += arr;
                    o.nj += nj;
                    o.smax = o.smax.max(sm);
                    o.jmin = o.jmin.min(j0);
                    o.jmax = o.jmax.max(j1);
                    o.reta = o.reta.max(re);
                    o.rtot = o.rtot.max(rt);
                    o.lc = o.lc.max(lc);
                    o.li = o.li.max(li);
                    o.step_max = o.step_max.max(pm);
                    o.fails.extend(fails);
                }
            });
        }
    });
    let o = tot.into_inner().unwrap();
    println!(
        "(C9)(1): {} bands x 2 sides, {} cells, {} followed \
alone, {} arrivals with z>={:e}, max step {}, undecided \
{}; time {:.1} s",
        nb.load(Relaxed),
        o.cell,
        o.alone,
        o.arr,
        q.zmin,
        o.step_max,
        o.ind.len(),
        td.elapsed().as_secs_f64()
    );
    for z in o.ind.iter().take(8) {
        println!("   {z:?}")
    }
    println!(
        "(C9)(2): {} triples s_j>0, j from {} to {}, s_j <= \
{:.3e}; variation of h / eta <= {:.4}, total variation \
/ 0.06 <= {:.4}; part excluded next to the fold: \
s<{:.1e}, image <{:.1e}; failures {}",
        o.nj,
        o.jmin,
        o.jmax,
        o.smax,
        o.reta,
        o.rtot,
        o.lc,
        o.li,
        o.fails.len()
    );
    for z in o.fails.iter().take(8) {
        println!("   {z:?}")
    }
}
