//! Exact replays for the revised O manuscript (rational arithmetic).
//! A_L(b) on a finite metric space X with map F equals the minimum cycle mean of the
//! complete digraph with weights b(u) + L d(F u, v) (cycle formula). Karp's algorithm, exact.
use num_rational::BigRational as Q;
use num_bigint::BigInt;
use num_traits::{Zero, Signed};

fn q(n: i64, d: i64) -> Q { Q::new(BigInt::from(n), BigInt::from(d)) }

fn min_cycle_mean(w: &Vec<Vec<Q>>) -> Q {
    let n = w.len();
    // D[k][v]: min weight of a walk with k edges ending at v (any start).
    let mut d: Vec<Vec<Option<Q>>> = vec![vec![Some(Q::zero()); n]];
    for k in 1..=n {
        let mut row = vec![None; n];
        for v in 0..n { let mut best: Option<Q> = None;
            for u in 0..n { if let Some(du) = &d[k-1][u] { let c = du + &w[u][v];
                best = Some(match best { None => c, Some(b) => if c < b { c } else { b } }); } }
            row[v] = best; }
        d.push(row);
    }
    let mut lam: Option<Q> = None;
    for v in 0..n { let dn = d[n][v].clone().unwrap(); let mut mx: Option<Q> = None;
        for k in 0..n { if let Some(dk) = &d[k][v] { let r = (&dn - dk) / Q::from_integer(BigInt::from((n - k) as i64));
            mx = Some(match mx { None => r, Some(m) => if r > m { r } else { m } }); } }
        let mx = mx.unwrap(); lam = Some(match lam { None => mx, Some(l) => if mx < l { mx } else { l } }); }
    lam.unwrap()
}
fn dp(p: i64, i: i64, j: i64) -> i64 { let t = (i - j).rem_euclid(p); t.min(p - t) }
fn kp(p: i64) -> Q { q((p * p) / 4, p) }
fn pos(x: Q) -> Q { if x.is_positive() { x } else { Q::zero() } }

fn main() {
    let mut fails = 0;
    println!("[1] Phase cycle C_p alone, b = +d_p(i,0) and b = -d_p(i,0); loss a(b)-A_L(b) vs (K_p-L)_+");
    for p in 2..=8i64 {
        for l4 in 0..=(4 * p) { let l = q(l4, 4);
            let mk = |s: i64| -> (Q, Q) { let b: Vec<Q> = (0..p).map(|i| q(s * dp(p, i, 0), 1)).collect();
                let w: Vec<Vec<Q>> = (0..p).map(|u| (0..p).map(|v| &b[u as usize] + &l * q(dp(p, u + 1, v), 1)).collect()).collect();
                let mean = b.iter().fold(Q::zero(), |a, x| a + x) / q(p, 1);
                (mean.clone(), mean - min_cycle_mean(&w)) };
            let (_, lp) = mk(1); let (_, lm) = mk(-1); let target = pos(kp(p) - &l);
            if lp != target { fails += 1; println!("FAIL p={} L={} +d_p loss {} target {}", p, l, lp, target); }
            if l4 == 0 { println!("  p={} L=0: +d_p loss {} = K_p {}, -d_p loss {}", p, lp, kp(p), lm);
                if lm >= target && target.is_positive() { println!("  (-d_p unexpectedly attains)"); } }
        }
    }
    println!("[2] Shear G(a,b)=(k b,0) on Z=[-k,k]x[-1,1], l1 norm, grid; T_grid(L) vs (1+k-L)_+");
    for &(kn, kd) in &[(1i64, 2i64), (1, 1), (2, 1)] { let k = q(kn, kd); let n = 3i64;
        let mut pts = vec![]; for i in -n..=n { for j in -n..=n { pts.push((&k * q(i, n), q(j, n))); } }
        let idx = |a: &Q, b: &Q| pts.iter().position(|(x, y)| x == a && y == b).unwrap();
        let g: Vec<usize> = pts.iter().map(|(_, b)| idx(&(&k * b), &Q::zero())).collect();
        for l4 in 0..=12i64 { let l = q(l4, 4);
            let w: Vec<Vec<Q>> = (0..pts.len()).map(|u| { let (a, b) = &pts[u]; let nz = a.abs() + b.abs();
                (0..pts.len()).map(|v| { let (ga, gb) = &pts[g[u]]; let (va, vb) = &pts[v];
                    -nz.clone() + &l * ((ga - va).abs() + (gb - vb).abs()) }).collect() }).collect();
            let t = -min_cycle_mean(&w); let target = pos(q(1, 1) + &k - &l);
            let naive = pos((q(1, 1) + &k) * (q(1, 1) - &l));
            if t != target { fails += 1; println!("FAIL k={} L={} T_grid {} target {}", k, l, t, target); }
            if l4 % 4 == 0 { println!("  k={} L={}: T_grid {} = (1+k-L)_+ ; per-mode guess (1+k)(1-L)_+ = {}", k, l, t, naive); }
        } }
    println!("[3] Product C_3 x shear(k=1/2) grid, b = d_3(i,0) - |z|_1 : loss vs (K_3-L)_+ + (1+k-L)_+");
    { let p = 3i64; let k = q(1, 2); let n = 2i64;
        let mut zs = vec![]; for i in -n..=n { for j in -n..=n { zs.push((&k * q(i, n), q(j, n))); } }
        let zi = |a: &Q, b: &Q| zs.iter().position(|(x, y)| x == a && y == b).unwrap();
        let nzs = zs.len(); let nv = (p as usize) * nzs;
        for l4 in 0..=8i64 { let l = q(l4, 4);
            let mut w = vec![vec![Q::zero(); nv]; nv]; let mut mean_min: Option<Q> = None; let _ = &mut mean_min;
            for u in 0..nv { let (iu, zu) = ((u / nzs) as i64, u % nzs); let (a, b) = &zs[zu];
                let bu = q(dp(p, iu, 0), 1) - a.abs() - b.abs(); let gz = zi(&(&k * b), &Q::zero());
                for v in 0..nv { let (iv, zv) = ((v / nzs) as i64, v % nzs);
                    let (ga, gb) = &zs[gz]; let (va, vb) = &zs[zv];
                    w[u][v] = &bu + &l * (q(dp(p, iu + 1, iv), 1) + (ga - va).abs() + (gb - vb).abs()); } }
            let loss = kp(p) - min_cycle_mean(&w);
            let target = pos(kp(p) - &l) + pos(q(1, 1) + &k - &l);
            if loss != target { fails += 1; println!("FAIL L={} loss {} target {}", l, loss, target); }
            println!("  L={}: loss {} target {}", l, loss, target);
        } }
    if fails == 0 { println!("PASS"); } else { println!("FAILURES {}", fails); std::process::exit(1); }
}
