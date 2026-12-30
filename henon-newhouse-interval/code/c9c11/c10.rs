// Fact (C10): a free arc next to a fold becomes long.
//
// STATEMENT. For every line and side, cut the interval [1.002H,1.197H] of distances to the fold into cells and remove
// those that can meet the forbidden zone of a fold. Neighbouring cells remain whose union has an image of length
// >=4e-3 at a time j0, at least 41 steps after the start and after the last time at which one of them was at <3e-5
// from a fold.
//
// METHOD. After J=22 steps the image of the point at distance s from the fold depends only on alpha=A s^2/2 (A=-a'_J,
// see fold_arc.rs): up to a transverse distance <1e-20 it is F^(J-1)(F(c)-(alpha,0)). The program follows nc cells in
// alpha. Then, for each possible value of A and each side, it looks in the image of [1.002H,1.197H] for a sequence of
// neighbouring cells that never entered a forbidden zone.
//
// ERROR TERMS. engine.rs, fold_arc.rs, and the transverse distance.
//
// USAGE.  c10 table.bin hmax threads nc [n=500 hp=1.065e-7 h=1.065e-7 length=4e-3 t=41 jr= hr=]      used: nc=450
//         h: half-width at the start; hp: half-width H' of the folds that are met; hr: value of H' at the step jr only.
//         Environment: WIDTHS=file "x y H" of the folds with a smaller half-width; STEP, OFFSET, BAND.
// OUTPUT. "not certified 0". One case remains with H'=1.065e-7, at x=-0.0071740165776829415; the run with BAND at this
// abscissa and jr=64 hr=4.2e-8 settles it.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
mod engine;
mod fold_arc;
use engine::*;
use fold_arc::*;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
#[derive(Clone, Copy)]
struct Cl {
    w: I,
    wp: I,
    tau: I,
    ok: bool,
    v: (I, I),
    al: f64,
    be: f64,
    gap: bool,
    alive: bool,
    pr: usize,
    x: I,
}
const NA: usize = 60;
const J: usize = 22;
struct Pr {
    jr: usize,
    hr: f64,
    n: f64,
    hp: f64,
    length: f64,
    t: usize,
}
/// Ok(max j0, cells removed); Err(reason, detail)
fn one_fold(mo: &Mo, b: &S, fe: &Fe, hh: f64, nc: usize, q: &Pr) -> Result<(usize, usize, usize), (u8, f64)> {
    let c = &mo.c;
    let ba = Base::new(mo, b, fe).ok_or((1u8, 0.))?;
    let o = mo.follow(b, fe, 0., 0., 40, false, 0.06);
    if o.len() <= J + 12 || ba.tail.len() <= J {
        return Err((1, 1.));
    }
    for j in 1..J {
        let p = &o[j];
        if p.x.mig() > 0.121 || p.tau.mig() > 0.251 {
            continue;
        }
        let sg = match mo.sig(&o, j) {
            Some(z) => z,
            None => return Err((2, j as f64)),
        };
        if ordinary(sg) {
            continue;
        }
        if ((p.tau - c.b * sg) / c.a28 - p.x).mig() < 2e-4 {
            return Err((2, j as f64));
        }
    }
    let sm = up(1.197 * hh);
    let (b1, b2) = (ba.leaf_arc(mo, fe, sm, J + 1, false), ba.leaf_arc(mo, fe, -sm, J + 1, false));
    if b1.len() <= J || b2.len() <= J {
        return Err((1, 2.));
    }
    let aa = I { lo: (-b1[J].a.d).lo.min((-b2[J].a.d).lo), hi: (-b1[J].a.d).hi.max((-b2[J].a.d).hi) };
    if aa.lo < 2. {
        return Err((1, 3.));
    }
    let wj = I { lo: b1[J].w.lo.min(b2[J].w.lo), hi: b1[J].w.hi.max(b2[J].w.hi) };
    if wj.mig() == 0. {
        return Err((1, 4.));
    }
    let ep = up(2. * up(wj.w() / wj.mig())) + 1e-15;
    let sh = up(up(0.51 * up(o[J].x.w() / wj.mig())) + up(sm * ba.tail[J].mag()));
    let h2 = pt(hh).sq() * pt(0.5);
    let g0 = (h2 * pt(1.002).sq() * pt(aa.lo)).lo;
    let g1 = (h2 * pt(1.197).sq() * pt(aa.hi)).hi;
    let mut al: Vec<f64> = (0..=nc).map(|k| g0 * (g1 / g0).powf(k as f64 / nc as f64)).collect();
    al[0] = g0;
    al[nc] = g1;
    let (x1, y1) = step(b.x, b.y);
    let mut p: Vec<(D2, D2)> = al.iter().map(|&a| (x1.p(D2::n(-a)), y1)).collect();
    // transverse distance at time J
    let mut e3 = 1f64;
    for _ in 0..J {
        e3 = up(e3 * 0.3)
    }
    let ej = up(up(up(2. * e3) * up(b.r + sm)) / wj.mig());
    let c0 = Cl {
        w: pt(1.),
        wp: Z0,
        tau: Z0,
        ok: true,
        v: (Z0, Z0),
        al: 2. * RHO,
        be: 2. * RHO,
        gap: false,
        alive: true,
        pr: 0,
        x: Z0,
    };
    let mut cl = vec![c0; nc];
    let da: Vec<f64> = (0..nc).map(|k| up(al[k + 1] - al[k])).collect();
    let mut removed = 0usize;
    // windows, one for each piece of the range of A
    let mut windows = vec![];
    for i in 0..NA {
        let u = aa.lo + (aa.hi - aa.lo) * i as f64 / NA as f64;
        let v = if i == NA - 1 { aa.hi } else { up(aa.lo + (aa.hi - aa.lo) * (i + 1) as f64 / NA as f64) };
        let lo = up((h2 * pt(1.002).sq() * pt(v) * pt(up(1. + ep))).hi + sh);
        let hi = dn((h2 * pt(1.197).sq() * pt(dn(u)) * pt(dn(1. - ep))).lo - sh);
        let kl = al.partition_point(|&a| a < lo);
        let kr = al.partition_point(|&a| a <= hi);
        windows.push((kl, kr.max(1) - 1, false))
    }
    let mut jm = 0;
    let mut mini = 999usize;
    for j in 1..=118 {
        // j: time; p = images at time j
        for k in 0..nc {
            let u = &mut cl[k];
            if !u.alive {
                continue;
            }
            let (xa, xb) = (p[k].0.h, p[k + 1].0.h);
            let er = up(up(u.w.mag() * u.al) + u.be) + 1e-16;
            let xprec = u.x;
            u.x = if !u.gap && u.w.mig() > 0. {
                iv(dn(xa.min(xb) - er), up(xa.max(xb) + er))
            } else {
                let m = pt(xa) - u.w * iv(0., da[k]);
                iv(m.lo.min(xb), m.hi.max(xb)) + sym(up(5. * er))
            };
            if u.x.w() > 0.05 {
                u.alive = false;
                removed += 1;
                continue;
            }
            if j == J {
                u.v = (Z0, pt(1.))
            }
            if j >= J && u.x.mig() <= 0.12 && !u.ok {
                u.alive = false;
                removed += 1;
                continue;
            }
            if j >= J && u.x.mig() <= 0.12 && u.tau.mig() <= 0.25 {
                let tr = up(ej * u.v.0.mag());
                if tr > 1e-9 {
                    u.alive = false;
                    removed += 1;
                    continue;
                }
                let me = up(e3 / dn(dn(u.w.mig() * wj.mig()) * dn(2. * hh)));
                let sg = sigb(mo, u.x + sym(1e-9), c.b * xprec + sym(1e-9));
                if !sg.map(ordinary).unwrap_or(false) {
                    let sg = match sg {
                        Some(z) => z.meet(iv(0.27, 0.46)).unwrap_or(z),
                        None => iv(0.27, 0.46),
                    };
                    let d = (u.tau + sym(me) - c.b * sg) / c.a28 - u.x - sym(1e-9);
                    if d.mig() < 1.2e-3 {
                        let so = if u.w.hi < 0. {
                            1.
                        } else if u.w.lo > 0. {
                            -1.
                        } else {
                            0.
                        };
                        if so == 0. {
                            u.alive = false;
                            removed += 1;
                            continue;
                        }
                        let r = if so > 0. { d } else { -d };
                        let r = r / iv(0.933, 1.067); // position of the fold c', counted outwards
                        let z1 = up(1.2 * if j == q.jr { q.hr } else { q.hp });
                        let z2 = up(up(2. * q.n + 1.) * z1);
                        if r.hi >= -z1 && r.lo <= z2 {
                            u.alive = false;
                            removed += 1;
                            continue;
                        }
                        if r.mig() < 3e-5 {
                            u.pr = j
                        }
                    }
                }
            }
            // go to time j+1
            let qq = u.tau - c.a28 * u.x;
            let nw = c.b * u.wp - c.a28 * u.x * u.w;
            let w2 = if u.ok {
                match (u.w * qq).meet(nw) {
                    Some(z) => z,
                    None => nw,
                }
            } else {
                nw
            };
            let nt = if u.ok && qq.mig() > 0. {
                Some(c.b / qq)
            } else if w2.mig() > 0. {
                Some(c.b * u.w / w2)
            } else {
                None
            };
            if w2.mig() > 0. {
                let (f, g) = if u.gap {
                    (up(4. * u.be) + 6. * RHO, up(0.3 * u.be) + 2. * RHO)
                } else {
                    (up(u.be + RHO), RHO)
                };
                u.al = up(u.al + up(f / w2.mig()));
                u.be = up(up(nt.map(|z| z.mag()).unwrap_or(1e9) * f) + g);
                u.gap = false
            } else if u.gap {
                u.alive = false;
                removed += 1;
                continue;
            } else {
                u.gap = true
            }
            u.ok = nt.is_some();
            u.tau = nt.unwrap_or(Z0);
            u.wp = u.w;
            u.w = w2;
            if j >= J {
                let v = u.v;
                u.v = (v.1 - c.a28 * u.x * v.0, c.b * v.0)
            }
        }
        if j >= q.t {
            let mut all_ok = true;
            for f in windows.iter_mut() {
                if f.2 {
                    continue;
                }
                let (mut lg, mut ok) = (0f64, false);
                for k in f.0..f.1 {
                    let u = &cl[k];
                    if !u.alive || u.pr + q.t > j && u.pr > 0 {
                        lg = 0.;
                        continue;
                    }
                    lg = dn(lg
                        + dn((p[k + 1].0.h - p[k].0.h).abs()
                            - up(4. * (up(u.w.mag().max(u.wp.mag()) * u.al) + u.be) + 2e-9)))
                    .max(0.);
                    if lg >= q.length {
                        ok = true;
                        break;
                    }
                }
                if ok {
                    f.2 = true;
                    jm = jm.max(j);
                    mini = mini.min(j)
                } else {
                    all_ok = false
                }
            }
            if all_ok {
                return Ok((jm, removed, mini));
            }
        }
        if cl.iter().all(|u| !u.alive) {
            return Err((3, j as f64));
        }
        for z in p.iter_mut() {
            *z = step(z.0, z.1)
        }
    }
    Err((4, windows.iter().filter(|f| !f.2).count() as f64))
}
/// reads the options, list of the bands, output
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let nc: usize = a[4].parse().unwrap();
    let mut q = Pr { jr: 0, hr: 0., n: 500., hp: 1.065e-7, length: 4e-3, t: 41 };
    let mut h0 = 1.065e-7;
    for m in a.iter().skip(5) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "n" => q.n = v,
            "hp" => q.hp = v,
            "h" => h0 = v,
            "length" => q.length = v,
            "jr" => q.jr = v as usize,
            "hr" => q.hr = v,
            "t" => q.t = v as usize,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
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
    let c = consts();
    let mo = Mo { t: &t, c };
    let td = std::time::Instant::now();
    let l = cover_folds(&mo, hm, nf);
    println!("{} bands, {} undecided, time {:.1} s", l.0.len(), l.2, td.elapsed().as_secs_f64());
    let g = |s: &str| std::env::var(s).ok().map(|v| v.parse::<f64>().unwrap());
    let stride = g("STEP").unwrap_or(1.) as usize;
    let dec = g("OFFSET").unwrap_or(0.) as usize;
    let bd = g("BAND");
    let nx = AtomicUsize::new(0);
    let tot = Mutex::new((0u64, 0usize, 0u64, 999usize, vec![]));
    let bs = &l.0;
    std::thread::scope(|z| {
        for _ in 0..nf {
            z.spawn(|| loop {
                let i = dec + stride * nx.fetch_add(1, Relaxed);
                if i >= bs.len() {
                    break;
                }
                let mut b = bs[i].0;
                if let Some(v) = bd {
                    if (b.x.h - v).abs() > 2e-10 {
                        continue;
                    }
                }
                let fe = match mo.tighten(&mut b) {
                    Ok(Some(z)) => z.0,
                    Ok(None) => continue,
                    Err(_) => {
                        tot.lock().unwrap().4.push((b.x.h, b.y.h, 0., 9, 0.));
                        continue;
                    }
                };
                let mut hs = vec![h0];
                for r in &reduced {
                    if (r.0 - b.x.h).abs() < 1e-6 && (r.1 - b.y.h).abs() < 1e-6 && !hs.contains(&r.2) {
                        hs.push(r.2)
                    }
                }
                for h in hs {
                    let mut res = Err((0, 0.));
                    for m in [1, 4] {
                        res = one_fold(&mo, &b, &fe, h, nc * m, &q);
                        if res.is_ok() {
                            break;
                        }
                    }
                    let mut o = tot.lock().unwrap();
                    o.0 += 1;
                    match res {
                        Ok((j, r, m)) => {
                            o.1 = o.1.max(j);
                            o.2 += r as u64;
                            o.3 = o.3.min(m)
                        }
                        Err((m, d)) => o.4.push((b.x.h, b.y.h, h, m, d)),
                    }
                }
            });
        }
    });
    let mut o = tot.into_inner().unwrap();
    o.4.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!(
        "(C10): {} pairs (band, H) x 2 sides x every curvature, \
j0 from {} to {}, {} cells removed, not certified {}; \
time {:.1} s",
        o.0,
        o.3,
        o.1,
        o.2,
        o.4.len(),
        td.elapsed().as_secs_f64()
    );
    for z in o.4.iter().take(12) {
        println!("   {z:?}")
    }
}
