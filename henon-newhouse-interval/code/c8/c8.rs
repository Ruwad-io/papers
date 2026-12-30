// Fact (C8): first arrivals at distance <=d0 from the fold of a line, from every line, true or prolonged.
//
// STATEMENT. For each band (or each prolonged line), each side and each class of distances to the fold, the program
// lists the families of folds that can be reached at the first arrival, the classes of distance to the new fold, and a
// lower bound for the stretch |dx_j/ds|. The least value of stretch/(2.8 d) is the number E.
//
// METHOD. Cells [sa,sb] of distances are followed from the fold (fold_arc.rs), and alone when the arc turns back
// (follow_cell8). A cell ends at a certain arrival, or in a hole, or at an exit from Z with a stretch >=gs, after which
// (C2) and (C3) apply. Undecided cells are cut. chains.py then computes the numbers Y_k from the edges.
//
// ERROR TERMS. engine.rs, fold_arc.rs. The factors fs=1.83=1.89/1.031 and fz=2.38=2.46/1.031 contain the ratio 1.031
// between length and abscissa for a slope <=1/4; the distance to a fold is |D|/theta with theta in [.933,1.067].
//
// USAGE.  c8 table.bin hmax threads output [key=value ...]
//         sa, sb: range of the distances d; src: 1 lines of the list, 2 prolonged lines (with virt=X*), 3 both;
//         cr: ratio of two classes of distance; s0: distances below s0 are in the class of the holes.
//         Environment: LIST=curvatures written by c4; FAM=file with the 58 families; STEP, OFFSET, BAND, TOL, DBG, DBS.
// OUTPUT. "undecided 0" and the value of E. The file contains the families (lines F) and the edges (lines A: family,
// class, family reached, first and last class reached, lower bound of the stretch). The number 65535 as a family means
// any arrival after an exit from Z; as a last class it means that the arrival is in a hole and the chain stops there.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
mod engine;
#[path = "../c9c11/fold_arc.rs"]
mod fold_arc;
#[path = "../c9c11/virtual_folds.rs"]
mod virtual_folds;
use engine::*;
use fold_arc::*;
use std::collections::HashMap;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
#[derive(Clone, Copy)]
struct Q {
    d0: f64,
    s0: f64,
    sv: f64,
    rat: f64,
    cr: f64,
    gm: f64,
    e: f64,
    zu: f64,
    fs: f64,
    fz: f64,
    virt: f64,
    n: usize,
    sa: f64,
    sb: f64,
    src: usize,
    lm: f64,
    rs: f64,
}
/// family of folds: box in (x,y), folds at less than about 1e-6 from each other
#[derive(Clone, Copy)]
struct Family {
    x: (f64, f64),
    y: (f64, f64),
}
/// edge: (family, class) -> (family, classes a..=b); family 65535: any arrival (exit from Z, then
/// (C2) and (C3))
type Key = (u16, u16, u16, u16, u16);
#[derive(Default)]
struct Res {
    ar: HashMap<Key, f64>,
    ind: Vec<(f64, f64, f64, usize, u8)>,
    cell: u64,
    alone: u64,
    e: f64,
    ee: (f64, f64, f64, usize),
    j0: usize,
    j1: usize,
    no_line: u64,
    nar: u64,
    thin: u64,
    dmin: f64,
    z1: f64,
    empties: u64,
    sec: u64,
}
/// list of the lines, families, classes of distance, edges, output
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let mut q = Q {
        d0: 3e-4,
        s0: 3.5e-8,
        sv: 1.19e-6,
        rat: 1.01,
        cr: 1.1,
        gm: 1e3,
        e: 1.3e5,
        zu: 0.02,
        fs: 1.83,
        fz: 2.38,
        virt: 3.59e-8,
        n: 92,
        sa: 0.,
        sb: 1.,
        src: 3,
        lm: 0.02,
        rs: 1.0005,
    };
    for m in a.iter().skip(5) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "d0" => q.d0 = v,
            "s0" => q.s0 = v,
            "sv" => q.sv = v,
            "rat" => q.rat = v,
            "cr" => q.cr = v,
            "gm" => q.gm = v,
            "e" => q.e = v,
            "zu" => q.zu = v,
            "fs" => q.fs = v,
            "fz" => q.fz = v,
            "virt" => q.virt = v,
            "n" => q.n = v as usize,
            "sa" => q.sa = v,
            "sb" => q.sb = v,
            "src" => q.src = v as usize,
            "lm" => q.lm = v,
            "rs" => q.rs = v,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
    let c = consts();
    let mo = Mo { t: &t, c };
    let td = std::time::Instant::now();
    let l = cover_folds(&mo, hm, nf);
    let mut bs: Vec<(S, Fe, f64)> = vec![];
    for (b, fe, _) in &l.0 {
        let n = (b.r / 1e-9).ceil().max(1.) as usize;
        for i in 0..n {
            let r = up(b.r / n as f64) + 1e-29;
            let d = b.r * ((2 * i + 1) as f64 / n as f64 - 1.);
            bs.push((
                S { x: b.x.p(D2::n(d)), y: b.y.p(D2::n(d).f(D2::n(b.m))), r, h: up(b.h + 1e-29), ..*b },
                *fe,
                0.,
            ))
        }
    }
    let nr = bs.len();
    // (C4)(2): curvature of each line (list written by c4.rs); without it, k in +-.274 and k' in +-68.
    // Columns: x, x low, y, y low, m, r, k min, k max, k', rest
    let li: Vec<[f64; 6]> = std::env::var("LIST")
        .map(|f| {
            let mut v: Vec<[f64; 6]> = std::fs::read_to_string(f)
                .unwrap()
                .lines()
                .map(|l| {
                    let z: Vec<f64> = l.split_whitespace().map(|z| z.parse().unwrap()).collect();
                    [z[0], z[2], z[5], z[6], z[7], z[8]]
                })
                .collect();
            v.sort_by(|a, b| a[0].partial_cmp(&b[0]).unwrap());
            v
        })
        .unwrap_or(vec![]);
    let rm = li.iter().map(|z| z[2]).fold(0f64, f64::max);
    let with_curvature = |b: &S, fe: &Fe| -> Option<Fe> {
        if li.is_empty() {
            return Some(*fe);
        }
        let (rx, ry) = (up(b.r + rm) + 1e-12, up(b.h + b.r + rm) + 1e-12);
        let i0 = li.partition_point(|z| z[0] < b.x.h - rx);
        let mut o: Option<(I, I)> = None;
        for z in &li[i0..] {
            if z[0] > b.x.h + rx {
                break;
            }
            if (z[1] - b.y.h).abs() > ry {
                continue;
            }
            let (a, e) = (iv(z[3], z[4]), pt(z[5]));
            o = Some(match o {
                None => (a, e),
                Some((p, q)) => (p.hull(a), q.hull(e)),
            })
        }
        o.map(|(k, k1)| Fe { k, k1, ..*fe })
    };
    // prolonged lines (C5); side = the side on which the leaf is
    if q.src & 2 > 0 {
        let vs = Mutex::new((vec![], 0usize));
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
                            vs.lock().unwrap().1 += 1;
                            continue;
                        }
                    };
                    let mut p = vec![(b, fe, 0)];
                    while let Some((b, fe, g)) = p.pop() {
                        let (v, d) = virtual_folds::list_virtual_folds(mr, &b, &fe, q.virt);
                        for w in &v {
                            if g < 4 {
                                p.push((w.s, w.fe, g + 1))
                            }
                        }
                        let mut o = vs.lock().unwrap();
                        o.1 += d.len();
                        o.0.extend(v.into_iter().map(|w| (w.s, w.fe, w.side)));
                    }
                });
            }
        });
        let (v, d) = vs.into_inner().unwrap();
        println!(
            "{} bands, {} undecided, {} after cutting in length; {} \
prolonged lines, undecided {}",
            l.0.len(),
            l.2,
            nr,
            v.len(),
            d
        );
        bs.extend(v);
    }
    // families
    // FAM=file: families already fixed (lines F); a thick band is put into every family that it touches
    let mut fa: Vec<Family> = vec![];
    let mut qf: Vec<Vec<u16>> = vec![vec![]; bs.len()];
    let bo = |b: &S| {
        let r = up(b.r + 1e-12);
        let h = up(b.h + b.r + 1e-12);
        ((dn(b.x.h - r), up(b.x.h + r)), (dn(b.y.h - h), up(b.y.h + h)))
    };
    if let Ok(p) = std::env::var("FAM") {
        for l in std::fs::read_to_string(p).unwrap().lines() {
            if let Some(z) = l.strip_prefix("F ") {
                let v: Vec<f64> = z.split(' ').map(|x| x.parse().unwrap()).collect();
                fa.push(Family { x: (v[1], v[2]), y: (v[3], v[4]) })
            }
        }
        for (i, (b, _, _)) in bs.iter().enumerate() {
            let (x, y) = bo(b);
            qf[i] = (0..fa.len())
                .filter(|&f| fa[f].x.0 <= x.1 && fa[f].x.1 >= x.0 && fa[f].y.0 <= y.1 && fa[f].y.1 >= y.0)
                .map(|f| f as u16)
                .collect();
        }
        println!("bands outside the families {}", qf.iter().filter(|z| z.is_empty()).count());
    } else {
        let mut mf: HashMap<(i64, i64), usize> = HashMap::new();
        for (i, (b, _, _)) in bs.iter().enumerate() {
            let k = ((b.x.h / 1e-6).round() as i64, (b.y.h / 1e-6).round() as i64);
            let n = *mf.entry(k).or_insert_with(|| {
                fa.push(Family { x: (9., -9.), y: (9., -9.) });
                fa.len() - 1
            });
            let (x, y) = bo(b);
            let f = &mut fa[n];
            f.x = (f.x.0.min(x.0), f.x.1.max(x.1));
            f.y = (f.y.0.min(y.0), f.y.1.max(y.1));
            qf[i] = vec![n as u16];
        }
    }
    let nc = ((q.d0 / q.s0).ln() / q.cr.ln()).ceil() as usize;
    let edge_d: Vec<f64> = (0..=nc).map(|i| if i == nc { q.d0 } else { q.s0 * q.cr.powi(i as i32) }).collect();
    println!(
        "{} families, {} classes of distance from {:e} to {:e}, \
time {:.1} s",
        fa.len(),
        nc,
        q.s0,
        q.d0,
        td.elapsed().as_secs_f64()
    );
    let ca = |d: f64| -> usize {
        let mut i = ((d / q.s0).ln() / q.cr.ln()).floor().max(0.) as usize;
        i = i.min(nc - 1);
        while i > 0 && edge_d[i] > d {
            i -= 1
        }
        while i + 1 < nc && edge_d[i + 1] <= d {
            i += 1
        }
        i
    };
    let step: usize = std::env::var("STEP").map(|s| s.parse().unwrap()).unwrap_or(1);
    let dec: usize = std::env::var("OFFSET").map(|s| s.parse().unwrap()).unwrap_or(0);
    let bd = std::env::var("BAND").ok().map(|s| s.parse::<f64>().unwrap());
    let dbg = std::env::var("DBG").is_ok();
    let nx = AtomicUsize::new(0);
    let nb = AtomicUsize::new(0);
    let tot = Mutex::new(Res { e: 9e99, j0: 999, dmin: 9., z1: 9e99, ..Default::default() });
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| {
                let mut r = Res { e: 9e99, j0: 999, dmin: 9., z1: 9e99, ..Default::default() };
                loop {
                    let i = dec + step * nx.fetch_add(1, Relaxed);
                    if i >= bs.len() {
                        break;
                    }
                    let (b0, f0, side) = bs[i];
                    if q.src & (if i < nr { 1 } else { 2 }) == 0 || qf[i].is_empty() {
                        continue;
                    }
                    if let Some(v) = bd {
                        if (b0.x.h - v).abs() > std::env::var("TOL").map(|z| z.parse().unwrap()).unwrap_or(2e-10) {
                            continue;
                        }
                    }
                    let mut b = b0;
                    let fe = if i >= nr {
                        f0
                    } else {
                        match mo.tighten(&mut b) {
                            Ok(Some(z)) => match with_curvature(&b, &z.0) {
                                Some(z) => z,
                                None => {
                                    r.empties += 1;
                                    continue;
                                }
                            },
                            Ok(None) => continue,
                            Err(_) => {
                                r.ind.push((b0.x.h, b0.y.h, 0., 0, 1));
                                continue;
                            }
                        }
                    };
                    nb.fetch_add(1, Relaxed);
                    let ba = match Base::new(&mo, &b, &fe) {
                        Some(z) => z,
                        None => {
                            r.ind.push((b.x.h, b.y.h, 0., 0, 2));
                            continue;
                        }
                    };
                    for sd in [1f64, -1.] {
                        if side != 0. && sd != side {
                            continue;
                        }
                        let mut p = vec![];
                        for k in 0..nc {
                            if i >= nr && edge_d[k + 1] <= q.sv
                                || edge_d[k + 1] <= q.sa * 1.0000001
                                || edge_d[k] >= q.sb * 0.9999999
                            {
                                continue;
                            }
                            p.push((edge_d[k], edge_d[k + 1], fe.k, k));
                        }
                        let mut ni = 0;
                        'c: while let Some((sa, sb, kk, kc)) = p.pop() {
                            r.cell += 1;
                            let fe = Fe { k: kk, ..fe };
                            let gs = (3.9e5 * sb).max(q.gm.min(q.zu / sb));
                            let br = ba.leaf_arc(&mo, &fe, sd * sb, q.n, false);
                            let mut o: Vec<Pc> = vec![];
                            let mut j = 1;
                            let mut reason = 3u8;
                            let last_cut = sb / sa < q.rat;
                            let mut are: Vec<(usize, f64, f64, f64, Vec<usize>)> = vec![]; // (step, g, d' min, d' max, families)
                            let mut sec: Option<(usize, usize, f64)> = None;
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
                                let g = dn(k.z.lo / sb);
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
                                        let healthy =
                                            su && surely_fold(sg) && k.mu.mag() <= 0.25 && k.x.mag() <= 0.12;
                                        if d.mig() <= q.d0 * 1.067 {
                                            // fold in front: x'=x+D/theta, theta in [.933,1.067];
                                            // y'=y+slope*(x'-x)
                                            let ec = d * iv(0.937, 1.072);
                                            let ec = iv(ec.lo.max(-3.3e-4), ec.hi.min(3.3e-4));
                                            let xp = k.x + ec;
                                            let yp =
                                                k.y + (k.mu.meet(iv(-0.25, 0.25)).unwrap_or(k.mu) + sym(1e-3)) * ec;
                                            let vi: Vec<usize> = (0..fa.len())
                                                .filter(|&f| {
                                                    fa[f].x.0 <= xp.hi
                                                        && fa[f].x.1 >= xp.lo
                                                        && fa[f].y.0 <= yp.hi
                                                        && fa[f].y.1 >= yp.lo
                                                })
                                                .collect();
                                            if vi.is_empty() {
                                                r.no_line += 1
                                            } else {
                                                let (dl, dh) = (dn(d.mig() / 1.067), up(d.mag() / 0.933).min(q.d0));
                                                let sharp = k.z.hi < 1.5 * k.z.lo
                                                    && (dh < 1.3 * dl
                                                        || d.w() <= 4. * k.z.hi * (sb / sa - 1.) + 2e-8);
                                                if dbg {
                                                    println!(
                                                        "  j={j} s {sa:.4e} {sb:.4e} g {g:.3e} z {:.3e} {:.3e} \
d' {dl:.3e} {dh:.3e} su {su} sharp {sharp} fam {vi:?}",
                                                        k.z.lo, k.z.hi
                                                    )
                                                }
                                                if !last_cut && (g < gs && !sharp || g < 2.887 * q.e * sb) {
                                                    reason = 0;
                                                    break;
                                                }
                                                if !sharp {
                                                    r.thin += 1
                                                }
                                                are.push((j, g, dl, dh, vi));
                                            }
                                            if healthy && up(d.mag() / 0.933) <= q.d0 {
                                                reason = 9;
                                                break;
                                            }
                                        }
                                        // healthy point at |D|<1e-3 that is not an arrival: (C3)(1)
                                        if healthy && d.mag() < 1e-3 && g * q.fz >= gs {
                                            are.push((j, g * q.fz, 0., 0., vec![]));
                                            reason = 9;
                                            break;
                                        }
                                    }
                                }
                                // exit from Z in the cone, or arrival in Z after such a trip: (C2), then (C3)
                                let sort = !k.zz && k.cone.0 < k.mu.lo && k.mu.hi < k.cone.1
                                    || j > 1 && k.x.mag() <= 0.2 && {
                                        let p = &o[j - 1];
                                        !p.zz && p.cone.0 < p.mu.lo && p.mu.hi < p.cone.1
                                    };
                                if g * q.fs >= gs && sort {
                                    are.push((j, g * q.fs, 0., 0., vec![]));
                                    reason = 9;
                                    break;
                                }
                                // exit with less stretch: kept in reserve, in case the computation stops before
                                // a better one
                                if g * q.fs >= 3.9e5 * sb && g > 1. && sort {
                                    sec = Some((are.len(), j, g * q.fs))
                                }
                                j += 1
                            }
                            // the computation seen from the fold stops when the image of [c,q] turns back: we then
                            // follow the cell alone
                            if reason == 3 {
                                // start of this second computation: the step at which the cell is best located,
                                // relative to its speed
                                let (mut i, mut mb, mut tl) = (0usize, 9e99f64, None);
                                let mut p3 = 0.3f64;
                                for k in 1..o.len() {
                                    if k > 1 {
                                        p3 = up(p3 * 0.3)
                                    }
                                    let z = &o[k];
                                    if k < 8
                                        || !(z.z.lo > 0.
                                            && z.z.hi < 1.05 * z.z.lo
                                            && z.x.w() < 1e-4
                                            && z.mu.w() < 1e-2)
                                        || br[k].w.mig() == 0.
                                    {
                                        continue;
                                    }
                                    let er = up(up(p3 * sb) / dn(br[k].w.mig() * z.z.lo));
                                    let t = tloc(&mo.c, &o, k);
                                    let (ry, u) = match t {
                                        Some(t) if up(1.5 * z.x.w()) * t.w() + er < 0.5 * z.y.w() => {
                                            (up(1.5 * z.x.w()) * t.w() + er, Some((t, er)))
                                        }
                                        _ => (0.5 * z.y.w(), None),
                                    };
                                    let ob = (z.x.w() + 4. * ry) / z.z.lo;
                                    if ob < mb {
                                        mb = ob;
                                        i = k;
                                        tl = u
                                    }
                                }
                                if i > 0 {
                                    match follow_cell8(&mo, &o[i], tl, i, sb, gs, &q, &fa) {
                                        Ok(l) => {
                                            are.retain(|z| z.0 <= i);
                                            are.extend(l);
                                            r.alone += 1;
                                            reason = 9
                                        }
                                        Err((m, d)) => {
                                            reason = m;
                                            if sb / sa < q.rs {
                                                if let Some(l) = d {
                                                    are.retain(|z| z.0 <= i);
                                                    are.extend(l);
                                                    reason = 9;
                                                    r.sec += 1
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if dbg && reason >= 3 && reason != 9 {
                                println!(
                                    "cell alone failed, reason {reason} s {sa:.6e} {sb:.6e} \
steps {} reserve {:?}",
                                    br.len(),
                                    sec
                                )
                            }
                            if (reason == 3 || reason >= 10) && sb / sa < q.rs {
                                if let Some((n, j, g)) = sec {
                                    are.truncate(n);
                                    are.push((j, g, 0., 0., vec![]));
                                    reason = 9;
                                    r.sec += 1
                                }
                            }
                            if reason == 9 {
                                for (j, g, dl, dh, vi) in are {
                                    r.nar += 1;
                                    let e = dn(g / up(2.8 * sb * 1.031));
                                    if e < r.e {
                                        r.e = e;
                                        r.ee = (b.x.h, sd * sb, g, j)
                                    }
                                    if vi.is_empty() {
                                        for &h in &qf[i] {
                                            let z = r.ar.entry((h, kc as u16, 65535, 0, 0)).or_insert(9e99);
                                            *z = z.min(g);
                                        }
                                        continue;
                                    }
                                    // v=65535: the arrival is certainly in a hole, the chain stops there
                                    r.j0 = r.j0.min(j);
                                    r.j1 = r.j1.max(j);
                                    r.dmin = r.dmin.min(dl);
                                    r.z1 = r.z1.min(dn(g * sa));
                                    let (u, v) = (
                                        if dl < q.s0 { 0 } else { ca(dl) },
                                        if dh < q.s0 { 65535 } else { ca(dh) },
                                    );
                                    for f in vi {
                                        for &h in &qf[i] {
                                            let z =
                                                r.ar.entry((h, kc as u16, f as u16, u as u16, v as u16))
                                                    .or_insert(9e99);
                                            *z = z.min(g);
                                        }
                                    }
                                }
                                continue;
                            }
                            let wide = (kk.w() + 2. * fe.k1.w() * sb / 3.) / 2.4;
                            if kk.w() > 1e-3 && sb / sa - 1. < wide {
                                let m = kk.mid();
                                p.push((sa, sb, iv(kk.lo, m), kc));
                                p.push((sa, sb, iv(m, kk.hi), kc));
                                continue;
                            }
                            if sb / sa < 1.000002 {
                                if dbg {
                                    println!(
                                        "undecided s={sb:e} reason {reason} j={j} steps {} gs {gs:.2e}",
                                        br.len()
                                    );
                                    for j in o.len().saturating_sub(24)..o.len() {
                                        let k = &o[j];
                                        println!(
                                            "    {j} x {:.5} a {:.1e} | z {:.2e} {:.2e} mu {:.3} \
{:.3} zz {} cone {:.2} {:.2} hull {:.1e} W {:.2e}",
                                            k.x.mid(),
                                            k.x.w(),
                                            k.z.lo,
                                            k.z.hi,
                                            k.mu.lo,
                                            k.mu.hi,
                                            k.zz,
                                            k.cone.0,
                                            k.cone.1,
                                            br[j].x.w(),
                                            br[j].w.mid()
                                        )
                                    }
                                }
                                r.ind.push((b.x.h, b.y.h, sd * sb, j, reason));
                                ni += 1;
                                if ni > 2 {
                                    break;
                                }
                                continue;
                            }
                            let m = (sa * sb).sqrt();
                            p.push((sa, m, kk, kc));
                            p.push((m, sb, kk, kc));
                        }
                    }
                }
                let mut o = tot.lock().unwrap();
                for (k, v) in r.ar {
                    let z = o.ar.entry(k).or_insert(9e99);
                    *z = z.min(v)
                }
                o.ind.extend(r.ind);
                o.cell += r.cell;
                o.nar += r.nar;
                o.no_line += r.no_line;
                o.thin += r.thin;
                o.alone += r.alone;
                o.sec += r.sec;
                o.j0 = o.j0.min(r.j0);
                o.j1 = o.j1.max(r.j1);
                o.dmin = o.dmin.min(r.dmin);
                o.z1 = o.z1.min(r.z1);
                if r.e < o.e {
                    o.e = r.e;
                    o.ee = r.ee
                }
            });
        }
    });
    let o = tot.into_inner().unwrap();
    println!(
        "(C8): {} bands, {} cells, {} raw edges, {} distinct \
edges, {} without a line in front, {} wide, {} followed \
alone, {} reserve exits; first arrivals at the steps {} \
to {}; undecided {}; time {:.1} s",
        nb.load(Relaxed),
        o.cell,
        o.nar,
        o.ar.len(),
        o.no_line,
        o.thin,
        o.alone,
        o.sec,
        o.j0,
        o.j1,
        o.ind.len(),
        td.elapsed().as_secs_f64()
    );
    println!(
        "E >= {:.5e}  (x {:.12}, s {:.4e}, growth {:.4e}, step \
{}); distance x growth at the first arrival >= {:.4e}; \
distance at the arrival >= {:.3e}",
        o.e, o.ee.0, o.ee.1, o.ee.2, o.ee.3, o.z1, o.dmin
    );
    for z in o.ind.iter().take(8) {
        println!("   {z:?}")
    }
    let mut w = std::io::BufWriter::new(std::fs::File::create(&a[4]).unwrap());
    writeln!(w, "# cr {} s0 {} d0 {} classes {}", q.cr, q.s0, q.d0, nc).unwrap();
    for (i, f) in fa.iter().enumerate() {
        writeln!(w, "F {i} {} {} {} {}", f.x.0, f.x.1, f.y.0, f.y.1).unwrap()
    }
    let mut v: Vec<_> = o.ar.into_iter().collect();
    v.sort_by_key(|z| z.0);
    for ((a, b, c, d, e), g) in v {
        writeln!(w, "A {a} {b} {c} {d} {e} {:e}", dn(g)).unwrap()
    }
}

/// A single cell, followed from step i in a box oriented along the tangent (like fold_arc::follow_cell), until a
/// certain arrival or a growth gs.
fn follow_cell8(
    mo: &Mo,
    p: &Pc,
    tl: Option<(I, f64)>,
    i: usize,
    sb: f64,
    gs: f64,
    q8: &Q,
    fa: &[Family],
) -> Result<Vec<(usize, f64, f64, f64, Vec<usize>)>, (u8, Option<Vec<(usize, f64, f64, f64, Vec<usize>)>>)> {
    let c = &mo.c;
    let mut are: Vec<(usize, f64, f64, f64, Vec<usize>)> = vec![];
    let mut der: Option<Vec<(usize, f64, f64, f64, Vec<usize>)>> = None;
    let mut gder = 0f64;
    let rx = sym(up(0.5 * p.x.w()) + 1e-17);
    let (ry, m0, mu0) = match tl {
        Some((t, e)) => (
            sym(up(up(3. * up(p.x.w() + 1e-17)) * t.w()) + up(e) + 1e-17),
            t.mid(),
            match (t + sym(e)).meet(p.mu) {
                Some(z) => z,
                None => return Ok(are),
            },
        ),
        None => (sym(up(0.5 * p.y.w()) + 1e-17), 0., p.mu),
    };
    let mut cc = (pt(p.x.mid()), pt(p.y.mid()));
    let (mut w, mut v) = ((pt(1.), pt(m0)), (pt(0.), pt(1.)));
    let mut b = (p.x, p.y);
    let mut t = (pt(1.), mu0);
    let mut r = pt(1.);
    let mut pe = Some(mu0);
    let mut before = false;
    for k in 1..=80 {
        let x = b.0;
        let g = |a: (I, I)| (a.1 - c.a28 * x * a.0, c.b * a.0);
        let q = match pe {
            Some(m) => m - c.a28 * x,
            None => {
                if t.0.mig() > 0. {
                    t.1 / t.0 - c.a28 * x
                } else {
                    iv(-9e9, 9e9)
                }
            }
        };
        t = g(t);
        r = match (r * q).meet(t.0) {
            Some(z) => z,
            None => return Err((10, der)),
        };
        t.0 = r;
        pe = if q.mig() > 0. {
            let z = c.b / q;
            Some(if t.0.mig() > 0. {
                match z.meet(t.1 / t.0) {
                    Some(y) => y,
                    None => return Ok(are),
                }
            } else {
                z
            })
        } else if t.0.mig() > 0. {
            Some(t.1 / t.0)
        } else {
            None
        };
        w = g(w);
        v = g(v);
        cc = f(c, cc.0, cc.1);
        let d = f(c, b.0, b.1);
        b = match ((cc.0 + w.0 * rx + v.0 * ry).meet(d.0), (cc.1 + w.1 * rx + v.1 * ry).meet(d.1)) {
            (Some(x), Some(y)) => (x, y),
            _ => return Ok(are),
        };
        if std::env::var("DBS").is_ok() {
            println!(
                "     +{k} (start {i}) x {:.5} width {:.2e} centre \
{:.2e} dy {:.1e} W {:.2e} {:.2e} v {:.1e} z {:.2e} rx \
{:.1e} ry {:.1e}",
                b.0.mid(),
                b.0.w(),
                cc.0.w(),
                b.1.w(),
                w.0.lo,
                w.0.hi,
                v.0.mag(),
                (p.z * t.0.abs()).lo,
                rx.hi,
                ry.hi
            )
        }
        if b.0.w() > q8.lm {
            return Err((11, der));
        }
        let (mut lo, mut hi, mut z, mut nb) = (f64::MIN, f64::MAX, false, 0);
        let ok = mo.t.for_cells(b.0, b.1, |q| {
            nb += 1;
            if q.z {
                z = true
            } else {
                lo = lo.max(q.lo);
                hi = hi.min(q.hi)
            }
        });
        if ok && nb == 0 || outside_q(b.0, b.1) {
            return Ok(are);
        }
        let zz = z || !ok;
        let zk = p.z * t.0.abs();
        let gr = dn(zk.lo / sb);
        let flat = t.1.mig() <= up(0.25 * t.0.mag());
        let mu = pe.unwrap_or(iv(-9e9, 9e9));
        if b.0.mig() <= 0.12 && flat {
            let sg = sigb(mo, b.0, b.1);
            if !sg.map(ordinary).unwrap_or(false) {
                let s = sg.unwrap_or(iv(0.27, 0.46));
                let s = s.meet(iv(0.27, 0.46)).unwrap_or(s);
                let me = match mu.meet(iv(-0.25, 0.25)) {
                    Some(z) => z,
                    None => mu,
                };
                let d = (me - c.b * s) / c.a28 - b.0;
                let healthy = sg.map(surely_fold).unwrap_or(false) && mu.mag() <= 0.25 && b.0.mag() <= 0.12;
                if d.mig() <= q8.d0 * 1.067 {
                    let ec = d * iv(0.937, 1.072);
                    let ec = iv(ec.lo.max(-3.3e-4), ec.hi.min(3.3e-4));
                    let xp = b.0 + ec;
                    let yp = b.1 + (me + sym(1e-3)) * ec;
                    let vi: Vec<usize> = (0..fa.len())
                        .filter(|&f| {
                            fa[f].x.0 <= xp.hi && fa[f].x.1 >= xp.lo && fa[f].y.0 <= yp.hi && fa[f].y.1 >= yp.lo
                        })
                        .collect();
                    if !vi.is_empty() {
                        if gr < 2.887 * q8.e * sb {
                            return Err((12, der));
                        }
                        are.push((i + k, gr, dn(d.mig() / 1.067), up(d.mag() / 0.933).min(q8.d0), vi));
                    }
                    if healthy && up(d.mag() / 0.933) <= q8.d0 {
                        return Ok(are);
                    }
                }
                if healthy && d.mag() < 1e-3 && gr * q8.fz >= gs {
                    are.push((i + k, gr * q8.fz, 0., 0., vec![]));
                    return Ok(are);
                }
            }
        }
        // (C2): once in the cone, the direction stays there until the return to Z
        let cone = !zz && (before || lo < mu.lo && mu.hi < hi);
        if gr * q8.fs >= gs && (cone || before && b.0.mag() <= 0.2) {
            are.push((i + k, gr * q8.fs, 0., 0., vec![]));
            return Ok(are);
        }
        if gr * q8.fs >= 3.9e5 * sb && gr > gder && (cone || before && b.0.mag() <= 0.2) {
            let mut l = are.clone();
            l.push((i + k, gr * q8.fs, 0., 0., vec![]));
            der = Some(l);
            gder = gr
        }
        before = cone;
    }
    Err((13, der))
}
