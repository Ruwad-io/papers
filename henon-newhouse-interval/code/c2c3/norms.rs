// Fact (C2), last part: the numbers N_k.
//
// STATEMENT. On the pieces of orbits of length k in Q, the norm of DF^k is at most N_k. The program bounds
// max N_k and the sum of N_k for k<=57, and the sum of .3^k N_k over all k>=0.
//
// METHOD. V_k(cell, sector) = largest stretch in k steps of a unit vector whose direction is in the sector, starting
// in the cell. Backwards recurrence: V_k = max (stretch * V_{k-1}(image cell, image sector)). For k>57 the
// inequality N_{i+j}<=N_i N_j gives the tail of the sum.
//
// ERROR TERMS. Rounding (interval.rs); the ends of the sectors use sin and cos of the standard library, widened by
// 1e-12 and 1e-14.
//
// USAGE.  norms k sectors K threads     cells of side 2^-k on the whole of Q, sectors of the angle in [0,pi)
//         used: norms 8 96 57 threads
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
mod interval;
use interval::*;
/// builds the graph of (cell, sector), then iterates the recurrence backwards
fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (k, m, kk, nf) = (a[0], a[1], a[2], a[3]);
    let c = consts();
    let h = 2f64.powi(-(k as i32));
    let x0 = (-1.34 / h).floor() as i32;
    let y0 = (-0.51 / h).floor() as i32;
    let nx = (2.68 / h) as i32 + 2;
    let ny = (0.94 / h) as i32 + 2;
    let mut num = vec![-1i32; (nx * ny) as usize];
    let mut ce = vec![];
    for j in 0..ny {
        for i in 0..nx {
            let x = iv((i + x0) as f64 * h, (i + x0 + 1) as f64 * h);
            let y = iv((j + y0) as f64 * h, (j + y0 + 1) as f64 * h);
            if !outside_q(x, y) {
                num[(j * nx + i) as usize] = ce.len() as i32;
                ce.push((x, y));
            }
        }
    }
    let rg =
        |x: I, o: i32, n: i32| (((x.lo / h).floor() as i32 - o).max(0), ((x.hi / h).floor() as i32 - o).min(n - 1));
    let n = ce.len();
    let pi = std::f64::consts::PI;
    // ends of the sectors: sector s = angles [pi s/m, pi (s+1)/m], widened by 1e-12
    let tr = |s: usize| -> (I, I) {
        let (t0, t1) = (pi * s as f64 / m as f64 - 1e-12, pi * (s + 1) as f64 / m as f64 + 1e-12);
        let (c0, c1) = (t0.cos(), t1.cos());
        let co = iv(c1.min(c0) - 1e-14, c0.max(c1) + 1e-14);
        let (s0, s1) = (t0.sin(), t1.sin());
        let top = if t0 <= pi / 2. && t1 >= pi / 2. { 1. } else { s0.max(s1) };
        (co, iv(s0.min(s1) - 1e-14, top + 1e-14))
    };
    let sec: Vec<(I, I)> = (0..m).map(tr).collect();
    // images: for each cell the list of cells; for each (cell, sector) the max stretch and an interval
    // of sectors
    let block = (n + nf - 1) / nf;
    let mut succ: Vec<Vec<u32>> = vec![vec![]; n];
    let mut g: Vec<(f32, u16, u16)> = vec![(0., 0, 0); n * m];
    std::thread::scope(|sc| {
        for ((su, gg), q) in succ.chunks_mut(block).zip(g.chunks_mut(block * m)).zip(0..nf) {
            let (ce, num, sec, c) = (&ce, &num, &sec, &c);
            sc.spawn(move || {
                for t in 0..su.len() {
                    let (x, y) = ce[q * block + t];
                    let (u, v) = f(c, x, y);
                    let (a, b) = rg(u, x0, nx);
                    let (p, r) = rg(v, y0, ny);
                    for j in p..=r {
                        for i in a..=b {
                            let z = num[(j * nx + i) as usize];
                            if z >= 0 {
                                su[t].push(z as u32)
                            }
                        }
                    }
                    for s in 0..m {
                        let (co, si) = sec[s];
                        let wx = si - c.a28 * x * co;
                        let wy = c.b * co;
                        let l = (wx.sq() + wy.sq()).sqrt().hi;
                        let l = (l as f32).next_up();
                        // angle of the image: hull of the four corners, if it does not contain 0
                        let (mut lo, mut hi) = (f64::MAX, f64::MIN);
                        let mut ok = !(wx.lo <= 0. && wx.hi >= 0. && wy.lo <= 0. && wy.hi >= 0.);
                        if ok {
                            let r0 = wy.mid().atan2(wx.mid());
                            for xx in [wx.lo, wx.hi] {
                                for yy in [wy.lo, wy.hi] {
                                    let mut d = yy.atan2(xx) - r0;
                                    if d > pi {
                                        d -= 2. * pi
                                    }
                                    if d < -pi {
                                        d += 2. * pi
                                    }
                                    lo = lo.min(d);
                                    hi = hi.max(d)
                                }
                            }
                            lo += r0 - 1e-11;
                            hi += r0 + 1e-11;
                            if hi - lo > 3. {
                                ok = false
                            }
                        }
                        let (e, w) = if ok {
                            let e = (lo / pi * m as f64).floor();
                            (
                                (e as i64).rem_euclid(m as i64) as u16,
                                (((hi / pi * m as f64).floor() - e) as usize + 1).min(m) as u16,
                            )
                        } else {
                            (0, m as u16)
                        };
                        gg[t * m + s] = (l, e, w);
                    }
                }
            });
        }
    });
    println!("grid 2^-{k}, {n} cells, {m} sectors, {} arrows", succ.iter().map(|s| s.len()).sum::<usize>());
    let mut v = vec![1f32; n * m];
    let mut total = 1f64;
    let mut weighted = 1f64;
    let mut p3 = 1f64;
    let mut nmax57 = 0f64;
    let mut n1 = 0.;
    for kj in 1..=kk {
        let mut w = vec![0f32; n * m];
        std::thread::scope(|sc| {
            for (ww, q) in w.chunks_mut(block * m).zip(0..nf) {
                let (succ, g, v) = (&succ, &g, &v);
                sc.spawn(move || {
                    let mut mx = vec![0f32; m];
                    for t in 0..ww.len() / m {
                        let tt = q * block + t;
                        for x in mx.iter_mut() {
                            *x = 0.
                        }
                        for &j in &succ[tt] {
                            let vv = &v[j as usize * m..(j as usize + 1) * m];
                            for s in 0..m {
                                if vv[s] > mx[s] {
                                    mx[s] = vv[s]
                                }
                            }
                        }
                        for s in 0..m {
                            let (l, e, wd) = g[tt * m + s];
                            let mut b = 0f32;
                            for d in 0..wd as usize {
                                let z = (e as usize + d) % m;
                                if mx[z] > b {
                                    b = mx[z]
                                }
                            }
                            ww[t * m + s] = (l * b).next_up();
                        }
                    }
                });
            }
        });
        v = w;
        let nk = v.iter().fold(0f32, |a, b| a.max(*b)) as f64;
        if kj == 1 {
            n1 = nk
        }
        p3 = up(p3 * 0.30000000000000004);
        total = up(total + nk);
        weighted = up(weighted + up(p3 * nk));
        if kj <= 57 {
            nmax57 = nmax57.max(nk)
        }
        if kj <= 12 || kj % 5 == 2 {
            println!("k={kj} N_k<={nk:.4e} root {:.4}", nk.powf(1. / kj as f64));
        }
        if kj == 57 {
            println!(
                "k<=57: max N_k<={nmax57:.4e}, sum<={total:.4e}, sum \
.3^k N_k<={weighted:.4}, N_1<={n1:.4}"
            )
        }
    }
    // tail: N_{i+j}<=N_i N_j, and .3^K N_K = r<1: sum over k>K by blocks
    let nk = v.iter().fold(0f32, |a, b| a.max(*b)) as f64;
    let r = up(p3 * nk);
    println!(
        "tail: .3^{kk} N_{kk} <= {r:.3e}, so the total sum .3^k \
N_k <= {:.5}",
        up(weighted / (1. - r))
    );
}
