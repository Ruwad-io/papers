// Two additions to the facts (C4) and (C6).
//
// STATEMENT.
//   near:  (C4)(3). A healthy point with |D|<=1e-3, |x|<=.12, |m|<=1/4 and sigma in [.27,.46] satisfies stronger
//          inequalities: sigma in [.287,.439], |x|<=.0934, |m|<=.171. So such a point is far from the boundary of the
//          region in which passages are defined.
//   short: (C6)(7). For every line and both sides, the image of the arc 0<=d<=2e-8 next to the fold is shorter than
//          2.9e-8 at each of the first 31 steps. (The start d<1e-11 is included.)
//
// METHOD.
//   near:  the part |x|<=.12 of Z is covered by bands, as for the list of folds. A band is dropped if its past leaves
//          the covering, if |x|>.12 or |m|>1/4, if sigma is certainly outside [.27,.46], or if |D|>1e-3. It is kept
//          if the enclosures of sigma, x, m are in the ranges given on the command line; otherwise it is cut. The
//          program prints the hull of the enclosures over all bands that were kept. With the last two arguments 8 8
//          only the last 8 preimages and (H1) for k<=8 are used. So the result also holds for the points of model
//          curves (C6)(8), at least 8 steps after the start.
//   short: for each band of the list, the derivative of F^j along the leaf is bounded on the arc [0,2e-8]. The length
//          is at most this bound times 2e-8. The derivative of y_j is .3 times the derivative of x_{j-1}.
//
// ERROR TERMS. Those of ../c9c11/engine.rs.
//
// USAGE.  margins near  table.bin threads D sigma_min sigma_max x_max m_max [preimages k_max]
//                                                                                used: 1e-3 .275 .455 .118 .24 8 8
//         margins short table.bin threads hmax d steps                           used: 3e-17 2e-8 40
// OUTPUT. "0 undecided" (twice for short). near: the certified ranges. short: for each step j, "j:length/stretch".
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
mod engine;
use engine::*;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
/// reads the mode and its parameters, distributes the bands over the threads, prints the bounds
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[2]);
    let nf: usize = a[3].parse().unwrap();
    let mo = Mo { t: &t, c: consts() };
    let td = std::time::Instant::now();
    if a[1] == "near" {
        let v = |i: usize| a[i].parse::<f64>().unwrap();
        let (e, sl, sh, xm, mm) = (v(4), v(5), v(6), v(7), v(8));
        if a.len() > 9 {
            PAST.store(a[9].parse().unwrap(), Relaxed);
            PAST_H.store(a[10].parse().unwrap(), Relaxed);
            println!("uses at most {} preimages, and (H1) for k <= {}", a[9], a[10]);
        }
        let d = start_bands(&t);
        let nx = AtomicUsize::new(0);
        let out = Mutex::new((0u64, 0u64, 0u64, 9f64, 0f64, 0f64, 0f64, vec![]));
        std::thread::scope(|z| {
            for _ in 0..nf {
                z.spawn(|| loop {
                    let i = nx.fetch_add(1, Relaxed);
                    if i >= d.len() {
                        break;
                    }
                    let mut p = vec![(d[i], 0u32)];
                    let (mut n, mut g, mut ind) = (0u64, 0u64, 0u64);
                    let (mut s0, mut s1, mut x1, mut m1) = (9f64, 0f64, 0f64, 0f64);
                    let mut ex = vec![];
                    while let Some((s, pr)) = p.pop() {
                        n += 1;
                        if n > 300000 || pr > 90 {
                            ind += 1;
                            ex.push((s.x.h, s.y.h, s.r, s.h));
                            continue;
                        }
                        let cut = |p: &mut Vec<(S, u32)>, r: bool| {
                            let v = if r { split_length(&s) } else { split_height(&s) };
                            p.extend(v.iter().map(|z| (*z, pr + 1)))
                        };
                        let fe = match mo.past(&s) {
                            Pa::Empty => continue,
                            Pa::Vague(a, b) => {
                                cut(&mut p, a > b);
                                continue;
                            }
                            Pa::Good(z) => z,
                        };
                        let x = s.x.i() + sym(s.r);
                        if x.mig() > 0.12 || fe.m.mig() > 0.25 {
                            continue;
                        }
                        let o = mo.follow(&s, &fe, 0., 0., 45, false, 0.12);
                        if o.iter().any(|z| z.is_empty) {
                            continue;
                        }
                        let sg = match mo.sig(&o, 0) {
                            Some(z) => z,
                            None => {
                                cut(&mut p, s.r > s.h);
                                continue;
                            }
                        };
                        if ordinary(sg) {
                            continue;
                        }
                        let dd = (fe.m - mo.c.b * sg) / mo.c.a28 - s.x.i() - sym(s.r);
                        if dd.mig() > e {
                            continue;
                        }
                        if sg.lo >= sl && sg.hi <= sh && x.mag() <= xm && fe.m.mag() <= mm {
                            g += 1;
                            s0 = s0.min(sg.lo);
                            s1 = s1.max(sg.hi);
                            x1 = x1.max(x.mag());
                            m1 = m1.max(fe.m.mag());
                            continue;
                        }
                        cut(&mut p, s.r > s.h);
                    }
                    let mut o = out.lock().unwrap();
                    o.0 += n;
                    o.1 += g;
                    o.2 += ind;
                    o.3 = o.3.min(s0);
                    o.4 = o.4.max(s1);
                    o.5 = o.5.max(x1);
                    o.6 = o.6.max(m1);
                    o.7.extend(ex);
                });
            }
        });
        let o = out.into_inner().unwrap();
        println!(
            "near: |D|<={e:e}; {} boxes examined, {} kept, {} \
undecided; sigma in [{:.4},{:.4}], |x|<={:.4}, \
|m|<={:.4}; time {:.1} s",
            o.0,
            o.1,
            o.2,
            o.3,
            o.4,
            o.5,
            o.6,
            td.elapsed().as_secs_f64()
        );
        for z in o.7.iter().take(8) {
            println!("   {z:?}")
        }
    } else {
        let v = |i: usize| a[i].parse::<f64>().unwrap();
        let (hm, de, nj) = (v(4), v(5), v(6) as usize);
        let (bs, _, ind) = cover_folds(&mo, hm, nf);
        let nx = AtomicUsize::new(0);
        let out = Mutex::new((vec![0f64; nj + 1], vec![0f64; nj + 1], 0u64, 0u64));
        std::thread::scope(|z| {
            for _ in 0..nf {
                z.spawn(|| loop {
                    let i = nx.fetch_add(1, Relaxed);
                    if i >= bs.len() {
                        break;
                    }
                    let mut p = vec![(bs[i].0, 3u8)];
                    let mut n = 0;
                    let mut nn = 0;
                    let mut l = vec![0f64; nj + 1];
                    let mut g = vec![0f64; nj + 1];
                    while let Some((mut b, sides_left)) = p.pop() {
                        n += 1;
                        if n > 4000 {
                            nn += 1;
                            break;
                        }
                        let (mut fe, sg) = match mo.tighten(&mut b) {
                            Ok(Some(z)) => z,
                            Ok(None) => continue,
                            Err(_) => {
                                p.extend(split_height(&b).iter().map(|z| (*z, sides_left)));
                                continue;
                            }
                        };
                        let _ = &mut fe;
                        for (bit, sd) in [(1u8, 1f64), (2, -1.)] {
                            if sides_left & bit == 0 {
                                continue;
                            }
                            let (x, y) = if sd > 0. { (0., de) } else { (-de, 0.) };
                            let o = mo.follow_from(&b, &fe, Some(mo.c.b * sg), x, y, nj, false, 0.02);
                            if o.len() <= nj {
                                p.extend(split_height(&b).iter().map(|z| (*z, bit)));
                                continue;
                            }
                            for j in 1..=nj {
                                let u = o[j].dx.mag();
                                let w = if j == 1 { 1. } else { o[j - 1].dx.mag() };
                                let q = up(up(u * u) + up(0.0901 * up(w * w))).sqrt();
                                let q = up(q);
                                g[j] = g[j].max(q);
                                l[j] = l[j].max(up(q * de));
                            }
                        }
                    }
                    let mut o = out.lock().unwrap();
                    for j in 0..=nj {
                        o.0[j] = o.0[j].max(l[j]);
                        o.1[j] = o.1[j].max(g[j])
                    }
                    o.2 += n;
                    o.3 += nn;
                });
            }
        });
        let o = out.into_inner().unwrap();
        println!(
            "short: {} bands ({ind} undecided), {} after further \
cuts, {} undecided, d<={de:e}; time {:.1} s",
            bs.len(),
            o.2,
            o.3,
            td.elapsed().as_secs_f64()
        );
        for j in 1..=nj {
            print!("{j}:{:.2e}/{:.2} ", o.0[j], o.1[j]);
        }
        println!();
        println!("largest length: {:.3e}", o.0.iter().cloned().fold(0f64, f64::max));
    }
}
