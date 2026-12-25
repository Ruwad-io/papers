//! Check of the reduction NULLDET -> non-simple affine arrangement (Prop. complexity of the paper).
//! For random small integer matrices A (N x m), compare: (a) some N columns are dependent;
//! (b) the arrangement {(u_i+z).x = 1} U {(u_i+z).x = -R_i} in R^{N-1} is not simple.
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;
use std::env;
use std::fs;

type Q = BigRational;

fn parse_q(s: &str) -> Q {
    if let Some((a, b)) = s.split_once('/') {
        Q::new(a.trim().parse::<BigInt>().unwrap(), b.trim().parse::<BigInt>().unwrap())
    } else {
        Q::from_integer(s.trim().parse::<BigInt>().unwrap())
    }
}

/// Reduced row echelon form; returns (rref, pivot columns).
fn rref(mut a: Vec<Vec<Q>>) -> (Vec<Vec<Q>>, Vec<usize>) {
    let rows = a.len();
    if rows == 0 {
        return (a, vec![]);
    }
    let cols = a[0].len();
    let mut piv = vec![];
    let mut r = 0;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(p) = (r..rows).find(|&i| !a[i][c].is_zero()) else { continue };
        a.swap(r, p);
        let inv = Q::one() / a[r][c].clone();
        for j in 0..cols {
            a[r][j] = &a[r][j] * &inv;
        }
        for i in 0..rows {
            if i != r && !a[i][c].is_zero() {
                let f = a[i][c].clone();
                for j in 0..cols {
                    let t = &f * &a[r][j];
                    a[i][j] = &a[i][j] - &t;
                }
            }
        }
        piv.push(c);
        r += 1;
    }
    a.truncate(r);
    (a, piv)
}

/// Basis of the right kernel {x : A x = 0} of a rows x cols matrix (columns of the result as Vecs).
fn kernel(a: &[Vec<Q>], cols: usize) -> Vec<Vec<Q>> {
    let (r, piv) = rref(a.to_vec());
    let free: Vec<usize> = (0..cols).filter(|c| !piv.contains(c)).collect();
    let mut out = vec![];
    for &f in &free {
        let mut x = vec![Q::zero(); cols];
        x[f] = Q::one();
        for (i, &p) in piv.iter().enumerate() {
            x[p] = -r[i][f].clone();
        }
        out.push(x);
    }
    out
}

fn rank(a: &[Vec<Q>]) -> usize {
    if a.is_empty() {
        return 0;
    }
    rref(a.to_vec()).1.len()
}

/// Solve the square system M x = rhs; None if singular.
fn solve(m: &[Vec<Q>], rhs: &[Q]) -> Option<Vec<Q>> {
    let n = m.len();
    let aug: Vec<Vec<Q>> = (0..n)
        .map(|i| {
            let mut r = m[i].clone();
            r.push(rhs[i].clone());
            r
        })
        .collect();
    let (r, piv) = rref(aug);
    if piv.len() < n || piv.iter().any(|&p| p >= n) {
        return None;
    }
    Some((0..n).map(|i| r[i][n].clone()).collect())
}

fn subsets(m: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = vec![];
    let mut cur = vec![];
    fn rec(start: usize, m: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..m {
            cur.push(i);
            rec(i + 1, m, k, cur, out);
            cur.pop();
        }
    }
    rec(0, m, k, &mut cur, &mut out);
    out
}

/// Scale a rational vector to a primitive integer vector whose first nonzero entry is positive.

fn qi(x: i64) -> Q { Q::from_integer(BigInt::from(x)) }

/// non-simple iff some S (2 <= |S| <= n+1) has rank[G_S b_S] = rank G_S < |S|
fn nonsimple(g: &[Vec<Q>], b: &[Q], n: usize) -> bool {
    let m = g.len();
    for k in 2..=(n + 1).min(m) {
        for s in subsets(m, k) {
            let gs: Vec<Vec<Q>> = s.iter().map(|&i| g[i].clone()).collect();
            let rg = rank(&gs);
            if rg < k {
                let gb: Vec<Vec<Q>> = s.iter().map(|&i| { let mut r = g[i].clone(); r.push(b[i].clone()); r }).collect();
                if rank(&gb) == rg { return true; }
            }
        }
    }
    false
}

fn main() {
    let mut seed: u64 = 20261221;
    let mut rnd = |k: i64| -> i64 { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; (seed % (2 * k as u64 + 1)) as i64 - k };
    let (big_n, m) = (3usize, 5usize);
    let n = big_n - 1;
    let (mut yes, mut no, mut skipped) = (0, 0, 0);
    for _ in 0..300 {
        let a: Vec<Vec<i64>> = (0..m).map(|_| (0..big_n).map(|_| rnd(2)).collect()).collect(); // columns w_i
        let wq: Vec<Vec<Q>> = a.iter().map(|w| w.iter().map(|&x| qi(x)).collect()).collect();
        if wq.iter().any(|w| w.iter().all(|x| x.is_zero())) || rank(&wq) < big_n { skipped += 1; continue; }
        let nulldet = subsets(m, big_n).iter().any(|s| rank(&s.iter().map(|&i| wq[i].clone()).collect::<Vec<_>>()) < big_n);
        // step 1: f = (1, s, s^2), s = H + 2 with H = max |entry|
        let s = 4i64;
        let f: Vec<Q> = (0..big_n).map(|j| qi(s.pow(j as u32))).collect();
        let u: Vec<Vec<Q>> = wq.iter().map(|w| {
            let fw: Q = w.iter().zip(&f).map(|(x, y)| x * y).sum();
            assert!(!fw.is_zero());
            (0..n).map(|j| &w[j] / &fw).collect()
        }).collect();
        // step 2: smallest integer t >= 1 such that P_t = (t, t^2, ...) avoids aff(u_A) for every
        // affinely dependent (n+1)-set A  (the paper gives an explicit polynomial-size bound)
        let mut t = 1i64;
        loop {
            let pt: Vec<Q> = (0..n).map(|j| qi(t.pow(j as u32 + 1))).collect();
            let bad = subsets(m, n + 1).iter().any(|sset| {
                let base = &u[sset[0]];
                let diffs: Vec<Vec<Q>> = sset[1..].iter().map(|&i| (0..n).map(|j| &u[i][j] - &base[j]).collect()).collect();
                let r = rank(&diffs);
                if r == n { return false; }
                let mut d2 = diffs.clone();
                d2.push((0..n).map(|j| &pt[j] - &base[j]).collect());
                rank(&d2) == r
            });
            if !bad { break; }
            t += 1;
        }
        let z: Vec<Q> = (0..n).map(|j| -qi(t.pow(j as u32 + 1))).collect();
        let rows: Vec<Vec<Q>> = u.iter().map(|ui| (0..n).map(|j| &ui[j] + &z[j]).collect()).collect();
        // step 3 + 4: G rows -(u_i+z) with b = 1 (slack 1 - (u_i+z).x) and rows (u_i+z) with b = R_i
        let k = 1_000_000i64;
        let mut g = vec![]; let mut b = vec![];
        for (i, r) in rows.iter().enumerate() {
            g.push(r.iter().map(|x| -x.clone()).collect::<Vec<Q>>()); b.push(qi(1));
            g.push(r.clone()); b.push(qi(k).pow(i as i32 + 1));
        }
        let half_ns = nonsimple(&g.iter().step_by(2).cloned().collect::<Vec<_>>(), &b.iter().step_by(2).cloned().collect::<Vec<_>>(), n);
        let full_ns = nonsimple(&g, &b, n);
        assert_eq!(nulldet, half_ns, "reduction step 3 fails on {:?}", a);
        assert_eq!(nulldet, full_ns, "parallel hyperplanes change the answer on {:?}", a);
        if nulldet { yes += 1 } else { no += 1 }
    }
    println!("reduction check N=3, m=5: {yes} yes-instances, {no} no-instances, {skipped} skipped (zero column or rank < N); all agree");
}
