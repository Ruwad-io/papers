// Fact (C2): the zone Z, the table of cones outside Z, growth and curvature outside Z.
//
// STATEMENT. The attractor is covered by square cells of side 2^-k. Outside a zone Z next to the folds, each cell
// has a cone of directions (an interval of slopes) such that:
//   - DF maps the cone of a cell into the cone of the next cell, with an angular margin >= .003 radian, until the
//     arrival in Z, where the slope is at most .16;
//   - at the arrival in Z a vector of the cone is at least 1.89 times longer than at any earlier time of the trip;
//   - if the orbit stays outside Z the vector grows at least like C e^(n/10);
//   - the sum of the inverses of the lengths, up to and including the arrival, is at most 20.7 for a vector of length 1;
//   - a leaf that leaves Z with curvature <=1 has curvature <=42.5 during the trip and <=.1654 at the arrival;
//   - bounds for the derivative of the logarithm of the stretch.
//
// METHOD. (1) Covering: cells that meet Q, then repeated removal of the cells without a predecessor. After m rounds
// the covering contains every point that has m preimages in Q. (2) The cones are found in plain floating point; this
// step proves nothing. (3) Everything is then verified with intervals: for each cell and each possible successor the
// image of the cone is computed, and the quantities above are bounded by fixed points on the graph of cells. The last
// iterate is checked again with outward rounding ("violated 0").
//
// ERROR TERMS. Only rounding (interval.rs). The successors of a cell are all cells that meet the interval image.
//
// The zone is Z = {-wg <= x-c(y) <= wd} with c(y)=-0.0115/y-0.0385 (|y| replaced by at least .1), a rough
// approximation of the abscissa of the folds. This choice needs no justification: only the result is verified.
//
// USAGE.  c2 k wg,wd(y<0),wd(y>0) margin_rad iterations table.bin
//         used: c2 12 0.055,0.0434,0.055 0.00302 60 table.bin
// OUTPUT. The certified numbers, and the binary table read by all other programs: header (k, side, sizes, number of
// cells, bound for the derivative at the arrival), then for each cell: position, in Z or not, cone, bound for the
// curvature, least stretch until the arrival. "faults 0" and "violated 0" mean that every inequality was verified.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
mod interval;
use interval::*;
use std::io::Write;
#[derive(Clone, Copy)]
struct Cell {
    ix: i32,
    iy: i32,
    z: bool,
    lo: f64,
    hi: f64,
    kap: f64,
}
struct G {
    h: f64,
    nx: i32,
    ny: i32,
    x0: i32,
    y0: i32,
}
impl G {
    /// the cell (i,j) as a box
    fn bx(&self, i: i32, j: i32) -> (I, I) {
        (
            iv((i + self.x0) as f64 * self.h, (i + self.x0 + 1) as f64 * self.h),
            iv((j + self.y0) as f64 * self.h, (j + self.y0 + 1) as f64 * self.h),
        )
    }
    // h is a power of 2: divisions by h are exact
    /// indices of the cells that meet an interval
    fn rg(&self, x: I, o: i32, n: i32) -> (i32, i32) {
        (((x.lo / self.h).floor() as i32 - o).max(0), ((x.hi / self.h).floor() as i32 - o).min(n - 1))
    }
}
/// rough abscissa c(y) of the folds
fn fold_curve(y: f64) -> f64 {
    let y = if y.abs() < 0.1 { 0.1f64.copysign(y) } else { y };
    -0.0115 / y - 0.0385
}
/// covering, cones, then verification with intervals
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let k: i32 = a[1].parse().unwrap();
    let ww: Vec<f64> = a[2].split(',').map(|s| s.parse().unwrap()).collect();
    let (wg, wdn, wdp) = (ww[0], ww[1], ww[2]);
    let margin: f64 = a[3].parse().unwrap();
    let iterations: usize = a[4].parse().unwrap();
    let c = consts();
    let h = 2f64.powi(-k);
    let x0 = (-1.34 / h).floor() as i32;
    let y0 = (-0.51 / h).floor() as i32;
    let g = G { h, nx: (2.68 / h) as i32 + 2, ny: (0.94 / h) as i32 + 2, x0, y0 };
    let n = (g.nx * g.ny) as usize;
    let id = |i: i32, j: i32| (j * g.nx + i) as usize;
    // 1. covering: after m rounds, alive[c] is true for every cell that contains a point with m
    // preimages in Q
    let mut alive = vec![false; n];
    for j in 0..g.ny {
        for i in 0..g.nx {
            let (x, y) = g.bx(i, j);
            alive[id(i, j)] = !outside_q(x, y);
        }
    }
    let inside = alive.clone();
    println!("h=2^-{k}, cells that meet Q: {}", alive.iter().filter(|b| **b).count());
    let mut rounds = 0;
    for _ in 0..iterations {
        rounds += 1;
        let mut w = vec![false; n];
        for j in 0..g.ny {
            for i in 0..g.nx {
                if alive[id(i, j)] {
                    let (x, y) = g.bx(i, j);
                    let (u, v) = f(&c, x, y);
                    let (a, b) = g.rg(u, x0, g.nx);
                    let (p, q) = g.rg(v, y0, g.ny);
                    for jj in p..=q {
                        for ii in a..=b {
                            if inside[id(ii, jj)] {
                                w[id(ii, jj)] = true;
                            }
                        }
                    }
                }
            }
        }
        if w == alive {
            break;
        }
        for t in 0..n {
            w[t] &= alive[t];
        }
        alive = w;
    }
    println!(
        "covering: {rounds} rounds, so it is valid for every \
point with {rounds} preimages in Q"
    );
    let mut num = vec![-1i32; n];
    let mut ce: Vec<Cell> = vec![];
    for j in 0..g.ny {
        for i in 0..g.nx {
            if alive[id(i, j)] {
                num[id(i, j)] = ce.len() as i32;
                let (x, y) = g.bx(i, j);
                ce.push(Cell {
                    ix: i,
                    iy: j,
                    z: {
                        let e = x.mid() - fold_curve(y.mid());
                        e >= -wg && e <= if y.mid() < 0. { wdn } else { wdp }
                    },
                    lo: 1.,
                    hi: -1.,
                    kap: 1.,
                });
            }
        }
    }
    let nz_c = ce.iter().filter(|c| c.z).count();
    println!(
        "attractor: {} cells; in Z {} (x from {:.4} to {:.4}), \
outside Z {}",
        ce.len(),
        nz_c,
        ce.iter().filter(|c| c.z).map(|c| (c.ix + x0) as f64 * h).fold(9., f64::min),
        ce.iter().filter(|c| c.z).map(|c| (c.ix + x0 + 1) as f64 * h).fold(-9., f64::max),
        ce.len() - nz_c
    );
    let succ: Vec<Vec<u32>> = ce
        .iter()
        .map(|q| {
            let (x, y) = g.bx(q.ix, q.iy);
            let (u, v) = f(&c, x, y);
            let (a, b) = g.rg(u, x0, g.nx);
            let (p, r) = g.rg(v, y0, g.ny);
            let mut s = vec![];
            for jj in p..=r {
                for ii in a..=b {
                    let m = num[id(ii, jj)];
                    if m >= 0 {
                        s.push(m as u32)
                    }
                }
            }
            s
        })
        .collect();
    // 2. cones, as intervals of slopes, in plain floating point: seed on the cells without predecessor
    // outside Z, then the smallest invariant field with a margin
    let mut has_pred = vec![false; ce.len()];
    for (i, s) in succ.iter().enumerate() {
        if !ce[i].z {
            for &j in s {
                has_pred[j as usize] = true;
            }
        }
    }
    for t in 0..ce.len() {
        if !ce[t].z && !has_pred[t] {
            let (x, y) = g.bx(ce[t].ix, ce[t].iy);
            let u = |xx: f64, yy: f64| {
                let xq = yy / 0.3;
                let yq = xx - 1. + 1.4 * xq * xq;
                let e = xq - fold_curve(yq);
                let wd = if yq < 0. { wdn } else { wdp };
                let d = (if e < 0. { e / wg } else { e / wd }).clamp(-1.2, 1.2);
                let am = 0.3f64.atan2(2.8 * wg + 0.108);
                let ap = 0.3f64.atan2(-2.8 * wd + 0.108) - std::f64::consts::PI;
                (if d < 0. { -d * am } else { d * ap }).tan()
            };
            let v = [u(x.lo, y.lo), u(x.hi, y.lo), u(x.lo, y.hi), u(x.hi, y.hi)];
            let (p, q) = (v.iter().cloned().fold(9e9, f64::min), v.iter().cloned().fold(-9e9, f64::max));
            ce[t].lo = p.min(q);
            ce[t].hi = p.max(q);
        }
    }
    let inflate = 1.02 * margin;
    let mut round = 0;
    loop {
        round += 1;
        let mut ch = 0usize;
        let mut bad = 0;
        for t in 0..ce.len() {
            if ce[t].z || ce[t].lo > ce[t].hi {
                continue;
            }
            let q = ce[t];
            let (x, _) = g.bx(q.ix, q.iy);
            let d1 = (-2.8 * x.lo + q.lo).min(-2.8 * x.hi + q.lo);
            let d2 = (-2.8 * x.lo + q.hi).max(-2.8 * x.hi + q.hi);
            if d1 <= 0. && d2 >= 0. {
                bad += 1;
                let (_, y) = g.bx(q.ix, q.iy);
                println!("   no finite image: x={:.5} y={:.5} slopes [{:.4},{:.4}]", x.lo, y.lo, q.lo, q.hi);
                continue;
            }
            let (p, r) = (0.3 / d2, 0.3 / d1);
            let (p, r) = (p.min(r), p.max(r));
            let p = (p.atan() - inflate).max(-1.57).tan();
            let r = (r.atan() + inflate).min(1.57).tan();
            for &j in &succ[t] {
                let e = &mut ce[j as usize];
                if e.z {
                    continue;
                }
                if e.lo > e.hi {
                    e.lo = p;
                    e.hi = r;
                    ch += 1
                } else {
                    if p < e.lo - 1e-9 {
                        e.lo = p - 1e-8;
                        ch += 1
                    }
                    if r > e.hi + 1e-9 {
                        e.hi = r + 1e-8;
                        ch += 1
                    }
                }
            }
        }
        if ch == 0 || round > 400 || bad > 0 {
            println!(
                "cones: {round} rounds, changes {ch}, cells without \
finite image {bad}"
            );
            if ch > 0 {
                println!("FAILED");
                return;
            }
            break;
        }
    }
    let mut op: Vec<(f64, usize)> =
        ce.iter().enumerate().filter(|(_, q)| !q.z).map(|(i, q)| (q.hi.atan() - q.lo.atan(), i)).collect();
    op.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    if op.is_empty() || op[0].0.is_nan() {
        return;
    }
    println!(
        "opening: max {:.4} rad, 1/1000 quantile {:.4}, median {:.4}",
        op[0].0,
        op[op.len() / 1000].0,
        op[op.len() / 2].0
    );
    for &(o, i) in op.iter().take(3) {
        let (x, y) = g.bx(ce[i].ix, ce[i].iy);
        println!("   {:.4} at x={:.4} y={:.4}, slopes [{:.4},{:.4}]", o, x.lo, y.lo, ce[i].lo, ce[i].hi);
    }
    // 3. verification with intervals; everything printed below is certified
    let mut lam: Vec<f64> = vec![0.; ce.len()];
    let mut faults = 0;
    let mut slope: f64 = 0.;
    let mut margin_min = f64::MAX;
    // g2: square of the stretch, on the cell and its cone, cut into pieces
    let split = |w: I, m: usize| -> Vec<I> {
        (0..m)
            .map(|k| {
                iv(
                    if k == 0 { w.lo } else { w.lo + w.w() * k as f64 / m as f64 },
                    if k == m - 1 { w.hi } else { w.lo + w.w() * (k + 1) as f64 / m as f64 },
                )
            })
            .collect()
    };
    for t in 0..ce.len() {
        let q = ce[t];
        if q.z {
            continue;
        }
        let (x, _) = g.bx(q.ix, q.iy);
        let mut l2 = f64::MAX;
        let mut pmin = f64::MAX;
        let mut pmax = f64::MIN;
        for m in split(iv(q.lo, q.hi), 6) {
            let one = pt(1.) + m.sq();
            for xx in split(x, 2) {
                let d = -(c.a28 * xx) + m;
                if d.mig() == 0. {
                    faults += 1;
                    continue;
                }
                let p = c.b / d;
                pmin = pmin.min(p.lo);
                pmax = pmax.max(p.hi);
                let g2 = (d.sq() + c.b.sq()) / one;
                l2 = l2.min(g2.lo);
            }
        }
        lam[t] = dn(l2.max(0.).sqrt()).max(0.);
        for &j in &succ[t] {
            let e = ce[j as usize];
            if e.z {
                slope = slope.max(pmin.abs().max(pmax.abs()));
            } else {
                let me = (pmin.atan() - e.lo.atan()).min(e.hi.atan() - pmax.atan()) - 1e-12;
                margin_min = margin_min.min(me);
                if !(me > 0.) {
                    faults += 1
                }
            }
        }
    }
    println!(
        "invariance: faults {faults}, min angular margin {:.5} \
rad; max |slope| at the arrival in Z {:.5}",
        margin_min, slope
    );
    // R: least stretch until the arrival in Z.  R(t) <= stretch(t)*min(1 if a successor is in Z,
    // R(succ))
    let hz: Vec<usize> = (0..ce.len()).filter(|&t| !ce[t].z).collect();
    let fixed_point = |start: f64, op: &dyn Fn(usize, &[f64]) -> f64, growing: bool| -> (Vec<f64>, usize) {
        let mut r = vec![start; ce.len()];
        for it in 0..3000 {
            let mut ch = 0;
            for &t in hz.iter().rev() {
                let v = op(t, &r);
                if growing && v > r[t] * (1. + 1e-12) + 1e-300 || !growing && v < r[t] * (1. - 1e-12) {
                    r[t] = v;
                    ch += 1
                }
            }
            if ch == 0 {
                return (r, it);
            }
        }
        (r, 9999)
    };
    let (r, it) = fixed_point(
        1e9,
        &|t, r| {
            let mut m = f64::MAX;
            for &j in &succ[t] {
                let e = ce[j as usize];
                m = m.min(if e.z { 1. } else { r[j as usize] })
            }
            dn(dn(lam[t] * m) * (1. - 1e-11))
        },
        false,
    );
    // the final inequality is checked with outward rounding
    let mut ko = 0;
    for &t in &hz {
        for &j in &succ[t] {
            let v = if ce[j as usize].z { 1. } else { r[j as usize] };
            if !(r[t] <= dn(lam[t] * v)) {
                ko += 1
            }
        }
    }
    let mut rm = (f64::MAX, 0);
    for &t in &hz {
        if r[t] < rm.0 {
            rm = (r[t], t)
        }
    }
    let (x, y) = g.bx(ce[rm.1].ix, ce[rm.1].iy);
    println!(
        "length at the arrival / length at any earlier time >= \
{:.5} (rounds {it}, inequalities violated {ko}), worst \
start x={:.4} y={:.4}",
        rm.0, x.lo, y.lo
    );
    // growth outside Z: phi(t)*e^{.1} <= stretch*phi(succ)
    let e01 = up(0.1f64.exp()) * (1. + 1e-14);
    let (ph, it) = fixed_point(
        1.,
        &|t, r| {
            let mut m = f64::MAX;
            let mut any = false;
            for &j in &succ[t] {
                if !ce[j as usize].z {
                    m = m.min(r[j as usize]);
                    any = true
                }
            }
            if any {
                (dn(lam[t] * m) / e01) * (1. - 1e-11)
            } else {
                1.
            }
        },
        false,
    );
    let mut ko = 0;
    for &t in &hz {
        for &j in &succ[t] {
            if !ce[j as usize].z && !(up(ph[t] * e01) <= dn(lam[t] * ph[j as usize])) {
                ko += 1
            }
        }
    }
    let mn = hz.iter().map(|&t| ph[t]).fold(f64::MAX, f64::min);
    println!("growth e^(n/10): C >= {:.5} (rounds {it}, violated {ko})", mn);
    // sum of the inverses of the lengths, up to and including the arrival
    let (s, it) = fixed_point(
        0.,
        &|t, r| {
            let mut m: f64 = 0.;
            for &j in &succ[t] {
                m = m.max(if ce[j as usize].z { 0. } else { r[j as usize] })
            }
            up(up((1. + m) / lam[t]) * (1. + 1e-11))
        },
        true,
    );
    let mut ko = 0;
    for &t in &hz {
        for &j in &succ[t] {
            let v = if ce[j as usize].z { 0. } else { s[j as usize] };
            if !(up(up(1. + v) / lam[t]) <= s[t]) {
                ko += 1
            }
        }
    }
    println!(
        "sum of the inverses <= {:.3} (rounds {it}, violated {ko})",
        hz.iter().map(|&t| s[t]).fold(0., f64::max)
    );
    // curvature: K(succ) >= (.3K+.84u^3)/g^3, K>=1
    let kim = |t: usize, k: f64| -> f64 {
        let q = ce[t];
        let (x, _) = g.bx(q.ix, q.iy);
        let mut v: f64 = 0.;
        for m in split(iv(q.lo, q.hi), 12) {
            let one = pt(1.) + m.sq();
            let u = pt(1.) / one.sqrt();
            for xx in split(x, 4) {
                let g2 = ((m - c.a28 * xx).sq() + c.b.sq()) / one;
                v = v.max(((c.b * pt(k) + c.c084 * u * u.sq()) / (g2 * g2.sqrt())).hi)
            }
        }
        v
    };
    let mut kp = vec![1f64; ce.len()];
    let mut ka = vec![0f64; ce.len()];
    let mut arr: f64 = 0.;
    let mut it = 0;
    loop {
        it += 1;
        let mut ch = 0;
        arr = 0.;
        for &t in &hz {
            let v = kim(t, kp[t]);
            for &j in &succ[t] {
                let j = j as usize;
                if ce[j].z {
                    arr = arr.max(v);
                    ka[j] = ka[j].max(v)
                } else if v > kp[j] {
                    kp[j] = v * (1. + 1e-10);
                    ch += 1
                }
            }
        }
        if ch == 0 || it > 2000 {
            break;
        }
    }
    println!(
        "curvature (<=1 at the start): max during the trip \
{:.3}, at the arrival {:.9} (rounds {it})",
        hz.iter().map(|&t| kp[t]).fold(0., f64::max),
        arr
    );
    // A = derivative of the logarithm of the stretch, by length at the arrival. a_t=(DFt.(D2F(t,t)+k DF
    // n))/g^3 (by length of the image); TA(t)=|a_t|/R(image)+max TA(succ)
    let ad: Vec<f64> = (0..ce.len())
        .map(|t| {
            let q = ce[t];
            if q.z {
                return 0.;
            }
            let (x, _) = g.bx(q.ix, q.iy);
            let mut v: f64 = 0.;
            let k = iv(-kp[t], kp[t]);
            for m in split(iv(q.lo, q.hi), 4) {
                let one = pt(1.) + m.sq();
                let u = pt(1.) / one.sqrt();
                let w = u * m;
                for xx in split(x, 2) {
                    let gx = w - c.a28 * xx * u;
                    let gy = c.b * u;
                    let g2 = gx.sq() + gy.sq();
                    let ax = -(c.a28 * u.sq()) + k * (c.a28 * xx * w + u);
                    let ay = -(k * c.b * w);
                    v = v.max(((gx * ax + gy * ay) / (g2 * g2.sqrt())).mag())
                }
            }
            v
        })
        .collect();
    let mut ta = vec![0f64; ce.len()];
    let mut at_arrival: f64 = 0.;
    let mut it = 0;
    loop {
        it += 1;
        let mut ch = 0;
        at_arrival = 0.;
        for &t in &hz {
            let v = up(up(ta[t] / lam[t]) + ad[t]);
            for &j in &succ[t] {
                let j = j as usize;
                if ce[j].z {
                    at_arrival = at_arrival.max(v)
                } else if v > ta[j] {
                    ta[j] = v * (1. + 1e-10);
                    ch += 1
                }
            }
        }
        if ch == 0 || it > 2000 {
            break;
        }
    }
    println!(
        "derivative of the log, 0 at the start: during the trip \
{:.2}, at the arrival {:.3} (rounds {it})",
        hz.iter().map(|&t| ta[t]).fold(0., f64::max),
        at_arrival
    );
    for t in 0..ce.len() {
        ce[t].kap = if ce[t].z { ka[t] } else { kp[t] };
    }
    if a.len() > 5 {
        let mut o = std::io::BufWriter::new(std::fs::File::create(&a[5]).unwrap());
        for v in [k, 0, g.nx, g.ny, x0, y0, ce.len() as i32] {
            o.write_all(&v.to_le_bytes()).unwrap();
        }
        o.write_all(&at_arrival.to_le_bytes()).unwrap();
        for (t, q) in ce.iter().enumerate() {
            o.write_all(&q.ix.to_le_bytes()).unwrap();
            o.write_all(&q.iy.to_le_bytes()).unwrap();
            o.write_all(&(q.z as i32).to_le_bytes()).unwrap();
            for v in [q.lo, q.hi, q.kap, r[t]] {
                o.write_all(&v.to_le_bytes()).unwrap();
            }
        }
    }
}
