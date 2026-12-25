//! Checks for the theorem on wire maps confined to a common subspace (Sidon targets).
//! (a) the (m+1)-node chain producing the cubic parabola S_m: dimension of the span of
//!     the images of (M_e - I) over its wire maps (the k of the theorem);
//! (b) exhaustive check, for S_3 and S_4 and every subspace U of dimension k<=3 (k<=2 for m=4... see output),
//!     of |T|-|pi_U(T)| <= 2^k-1 and max_{d!=0} |S cap (S+d)| <= 2^{k+1}, S = pi_U(T);
//! (c) random plain circuits with translations on wires: |S_out| <= s * max(R,2)^2,
//!     R = max_{d!=0} |S_out cap (S_out + d)|.
use c_checks::{rank, Rng};
use std::collections::HashSet;

fn field_mul(a: u64, b: u64, m: u32, modp: u64) -> u64 { let mut r = 0; let mut a = a; let mut b = b; while b != 0 { if b & 1 == 1 { r ^= a; } b >>= 1; a <<= 1; if a >> m & 1 == 1 { a ^= modp; } } r }
fn cube(x: u64, m: u32, modp: u64) -> u64 { field_mul(x, field_mul(x, x, m, modp), m, modp) }
fn moduli(m: u32) -> u64 { match m { 3 => 0b1011, 4 => 0b10011, 5 => 0b100101, 6 => 0b1001001, 7 => 0b10000011, 8 => 0b100011011, _ => panic!() } }

/// reduce v modulo the subspace with echelon basis `basis` (leading bits distinct, sorted desc)
fn reduce(v: u64, basis: &[u64]) -> u64 { let mut v = v; for &b in basis { let hb = 63 - b.leading_zeros(); if v >> hb & 1 == 1 { v ^= b; } } v }

fn all_subspaces(n: u32, k: usize) -> Vec<Vec<u64>> {
    // enumerate subspaces via reduced row echelon bases
    let mut out = vec![]; let mut seen = HashSet::new();
    fn rec(n: u32, k: usize, start: u64, cur: &mut Vec<u64>, out: &mut Vec<Vec<u64>>, seen: &mut HashSet<Vec<u64>>) {
        if cur.len() == k { // canonical form: full reduction
            let mut b = cur.clone(); b.sort_by(|a, c| c.cmp(a));
            let mut e: Vec<u64> = vec![]; for &x in &b { let y = reduce(x, &e); if y == 0 { return; } e.push(y); e.sort_by(|a, c| c.cmp(a)); }
            // fully reduce
            for i in 0..e.len() { for j in 0..e.len() { if i != j { let hj = 63 - e[j].leading_zeros(); if e[i] >> hj & 1 == 1 { e[i] ^= e[j]; } } } }
            e.sort_by(|a, c| c.cmp(a));
            if seen.insert(e.clone()) { out.push(e); }
            return;
        }
        for v in start..(1u64 << n) { if reduce(v, cur) != 0 { cur.push(v); rec(n, k, v + 1, cur, out, seen); cur.pop(); } }
    }
    let mut cur = vec![]; rec(n, k, 1, &mut cur, &mut out, &mut seen); out
}

fn main() {
    // (a) chain for S_m: p(y) = y^3 as quadratic map of y in F2^m; a_{uv} = p(e_u+e_v)+p(e_u)+p(e_v)+p(0)
    for m in 3u32..=8 {
        let modp = moduli(m);
        let p = |y: u64| cube(y, m, modp);
        let mut imgs: Vec<u128> = vec![];
        for u in 0..m { for v in 0..u { imgs.push((p(1 << u | 1 << v) ^ p(1 << u) ^ p(1 << v)) as u128); } }
        println!("(a) m={m}: dim span of modifications of the chain = {} (m = {m})", rank(&imgs));
    }
    // (b)
    for &(m, kmax) in &[(3u32, 3usize), (4u32, 2usize)] {
        let modp = moduli(m); let n = 2 * m;
        let t: Vec<u64> = (0..(1u64 << m)).map(|x| x | (cube(x, m, modp) << m)).collect();
        for k in 0..=kmax {
            let subs = if k == 0 { vec![vec![]] } else { all_subspaces(n, k) };
            let (mut worst_fib, mut worst_r) = (0i64, 0usize);
            for u in &subs {
                let s: HashSet<u64> = t.iter().map(|&w| reduce(w, u)).collect();
                let lost = t.len() as i64 - s.len() as i64; worst_fib = worst_fib.max(lost);
                assert!(lost <= (1i64 << k) - 1);
                let sv: Vec<u64> = s.iter().cloned().collect();
                let mut cnt = std::collections::HashMap::new();
                for &a in &sv { for &b in &sv { if a != b { *cnt.entry(a ^ b).or_insert(0usize) += 1; } } }
                let r = cnt.values().cloned().max().unwrap_or(0); worst_r = worst_r.max(r);
                assert!(r <= 1 << (k + 1));
            }
            println!("(b) S_{m}, k={k}: {} subspaces; max |T|-|S| = {worst_fib} <= {}; max |S cap S+d| = {worst_r} <= {}", subs.len(), (1 << k) - 1, 1 << (k + 1));
        }
    }
    // (c) random plain circuits with translations
    let mut rng = Rng(12345); let n = 6u32; let full = 1u64 << n;
    let mut checked = 0; let mut tight = f64::MAX; let mut nonvac = 0;
    for _ in 0..200000 {
        let s = 2 + rng.below(9) as usize; let leaves = 1 + rng.below(s as u64) as usize;
        let mut sets: Vec<HashSet<u64>> = vec![];
        for _ in 0..leaves { // random affine subspace of dim 0..2
            let d = rng.below(3); let c = rng.below(full); let gens: Vec<u64> = (0..d).map(|_| rng.below(full)).collect();
            let mut a: HashSet<u64> = HashSet::new(); a.insert(c);
            for g in gens { let cur: Vec<u64> = a.iter().cloned().collect(); for x in cur { a.insert(x ^ g); } }
            sets.push(a);
        }
        for _ in leaves..s {
            let i = rng.below(sets.len() as u64) as usize; let j = rng.below(sets.len() as u64) as usize;
            let (ti, tj) = (rng.below(full), rng.below(full));
            let a: Vec<u64> = sets[i].iter().map(|x| x ^ ti).collect(); let b: Vec<u64> = sets[j].iter().map(|x| x ^ tj).collect();
            let mut res = HashSet::new();
            if rng.below(2) == 0 { for x in a { res.insert(x); } for y in b { res.insert(y); } } else { for &x in &a { for &y in &b { res.insert(x ^ y); } } }
            sets.push(res);
        }
        let out = sets.last().unwrap(); let ov: Vec<u64> = out.iter().cloned().collect();
        let mut cnt = std::collections::HashMap::new();
        for &a in &ov { for &b in &ov { if a != b { *cnt.entry(a ^ b).or_insert(0usize) += 1; } } }
        let r = cnt.values().cloned().max().unwrap_or(0).max(2);
        let bound = s * r * r; assert!(ov.len() <= bound, "violation");
        checked += 1; if bound < full as usize { nonvac += 1; tight = tight.min(bound as f64 / ov.len() as f64); }
    }
    println!("(c) {checked} random circuits (n=6, s<=10): |S|<=s*max(R,2)^2 always; non-vacuous cases {nonvac}, min ratio bound/|S| = {tight:.2}");
}
