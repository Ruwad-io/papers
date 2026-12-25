//! Exact rational checks for entropy bounds of "loop graphs".
//! A loop graph has one base vertex; every cycle returns to it, and loop k has
//! n_k returns and total return time at most T_k (rational upper bound).
//! (1) Per return: rho solves sum_k rho^{-n_k} = 1. We certify a rational r < rho
//!     (sum_k r^{-n_k} > 1) and a rational lower bound for log r (atanh series).
//! (2) Per unit time: s* solves sum_k exp(-s T_k) = 1. We certify a rational s < s*
//!     (sum_k exp(-s T_k) > 1) using lower bounds of exp(-x) by truncated series.
//! Usage: bornes loops "n1:T1,n2:T2,..." [mult1,mult2,...]
//!        bornes ym-disjoint <charts.json>
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero, ToPrimitive};
use std::env;

fn q(s: &str) -> Q {
    if let Some((a, b)) = s.split_once('/') {
        Q::new(a.parse::<BigInt>().unwrap(), b.parse::<BigInt>().unwrap())
    } else if let Some((i, f)) = s.split_once('.') {
        let neg = i.starts_with('-');
        let den = BigInt::from(10u32).pow(f.len() as u32);
        let ip: BigInt = i.trim_start_matches('-').parse().unwrap_or(BigInt::zero());
        let v = Q::new(ip * &den + f.parse::<BigInt>().unwrap(), den);
        if neg { -v } else { v }
    } else {
        Q::from_integer(s.parse().unwrap())
    }
}

fn powi(x: &Q, n: u32) -> Q { let mut r = Q::one(); for _ in 0..n { r = &r * x; } r }

/// Lower bound of exp(-x) for rational x >= 0: exp(-x) = exp(-x/2^j)^(2^j), and for
/// 0 <= y <= 1 the truncation after an odd power is a positive lower bound.
fn exp_neg_lower(x: &Q) -> Q {
    assert!(!x.is_negative());
    let mut j = 0u32; let mut y = x.clone();
    while y > Q::new(1.into(), 8.into()) { y = y / Q::from_integer(2.into()); j += 1; }
    let mut s = Q::zero(); let mut t = Q::one();
    for k in 0..12u32 { // terms k = 0..11, last one odd: lower bound
        s += &t; t = -&t * &y / Q::from_integer(BigInt::from(k + 1));
    }
    assert!(s.is_positive());
    let mut r = s; for _ in 0..j { r = &r * &r; } r
}

/// Lower bound of log r for r > 1: 2 atanh(y), y = (r-1)/(r+1), positive series truncated.
fn log_lower(r: &Q) -> Q {
    let y = (r - Q::one()) / (r + Q::one());
    let y2 = &y * &y; let mut t = y.clone(); let mut s = Q::zero();
    for k in 0..40u32 { s += &t / Q::from_integer(BigInt::from(2 * k + 1)); t = &t * &y2; }
    s * Q::from_integer(2.into())
}

fn f(x: &Q) -> f64 { x.to_f64().unwrap() }

fn loops(spec: &str) {
    let mut ls: Vec<(u32, Q)> = vec![];
    for item in spec.split(',') {
        let (n, t) = item.split_once(':').unwrap();
        let (n, mult) = match n.split_once('x') { Some((m, n)) => (n, m.parse::<u32>().unwrap()), None => (n, 1) };
        for _ in 0..mult { ls.push((n.parse().unwrap(), q(t))); }
    }
    // (1) per return: bisection in floating point, then exact certificate
    let g = |r: f64| ls.iter().map(|(n, _)| r.powi(-(*n as i32))).sum::<f64>() - 1.0;
    let (mut a, mut b) = (1.0f64, 4.0f64);
    for _ in 0..200 { let m = 0.5 * (a + b); if g(m) > 0.0 { a = m } else { b = m } }
    let scale = 1_000_000u64;
    let mut num = (a * scale as f64).floor() as u64;
    let r = loop {
        let r = Q::new(BigInt::from(num), BigInt::from(scale));
        let s: Q = ls.iter().map(|(n, _)| Q::one() / powi(&r, *n)).sum();
        if s > Q::one() { break r; } num -= 1;
    };
    let lr = log_lower(&r);
    println!("per_return: rho > r = {} ; log rho > {:.6} (float rho = {:.9}, log = {:.9})", r, f(&lr) - 5e-7, a, a.ln());
    // (2) per unit time
    let h = |s: f64| ls.iter().map(|(_, t)| (-s * f(t)).exp()).sum::<f64>() - 1.0;
    let (mut a, mut b) = (0.0f64, 10.0f64);
    for _ in 0..200 { let m = 0.5 * (a + b); if h(m) > 0.0 { a = m } else { b = m } }
    let scale = 10_000_000u64;
    let mut num = (a * scale as f64).floor() as u64;
    let s = loop {
        let s = Q::new(BigInt::from(num), BigInt::from(scale));
        let tot: Q = ls.iter().map(|(_, t)| exp_neg_lower(&(&s * t))).sum();
        if tot > Q::one() { break s; } num -= 1;
    };
    let tmax = ls.iter().map(|(n, t)| t / Q::from_integer(BigInt::from(*n))).fold(Q::zero(), |m, x| if x > m { x } else { m });
    println!("per_time: s* > {} = {:.7} (float {:.9}); crude bound log(r)/max(T_k/n_k) = {:.6}", s, f(&s), a, f(&lr) / f(&tmax));
}

fn dy(v: &serde_json::Value) -> Q { q(v.as_str().unwrap()) }

/// YM: 13 boxes = 0, j, -j (j=1,2,3), and the reversed boxes S_j (4,5,6) and -S_j.
/// Axis-aligned enclosures c +- |row| sums; every pair must be separated in x or in P.
fn ym_disjoint(path: &str) {
    let d: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let ch = d["charts"].as_array().unwrap();
    let mut boxes: Vec<(String, [Q; 4])> = vec![];
    for (i, c) in ch.iter().enumerate() {
        let mut b: Vec<Q> = vec![];
        for row in 0..2 {
            let cen = dy(&c["c"][row]);
            let w = dy(&c["m"][row][0]).abs() + dy(&c["m"][row][1]).abs();
            b.push(&cen - &w); b.push(&cen + &w);
        }
        let bb = [b[0].clone(), b[1].clone(), b[2].clone(), b[3].clone()];
        boxes.push((format!("{}", i), bb.clone()));
        if i > 0 { boxes.push((format!("-{}", i), [-bb[1].clone(), -bb[0].clone(), -bb[3].clone(), -bb[2].clone()])); }
    }
    let mut pairs = 0;
    for i in 0..boxes.len() { for j in i + 1..boxes.len() {
        let (a, b) = (&boxes[i].1, &boxes[j].1);
        let sep = a[1] < b[0] || b[1] < a[0] || a[3] < b[2] || b[3] < a[2];
        assert!(sep, "boxes {} and {} not separated", boxes[i].0, boxes[j].0);
        pairs += 1;
    }}
    for (n, b) in &boxes { println!("box {:>3}: 1e3 x in [{:.4}, {:.4}], 1e3 P in [{:.4}, {:.4}]", n, 1e3*f(&b[0]), 1e3*f(&b[1]), 1e3*f(&b[2]), 1e3*f(&b[3])); }
    println!("disjoint: {} boxes, {} pairs separated by an axis", boxes.len(), pairs);
}

fn main() {
    let a: Vec<String> = env::args().collect();
    match a[1].as_str() { "loops" => loops(&a[2]), "ym-disjoint" => ym_disjoint(&a[2]), _ => panic!("usage") }
}
