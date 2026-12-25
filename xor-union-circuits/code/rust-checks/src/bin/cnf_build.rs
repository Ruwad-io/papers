//! Builds the straight-line program (hence the Tseitin 3-CNF) of the new formulas F'_m:
//!   x in GF(2^m) (modulus X^m+X^{m/2}+1, m = 2*3^l)  ->  z = x^3 via y = x^2 (linear),
//!   Karatsuba product x*y, reduction mod the trinomial;
//!   message (x,z) (2m bits) -> K = ceil(2m/r) symbols of GF(q), q = 2^r, r least with r*q >= 4m;
//!   Reed--Solomon evaluation at all beta in GF(q) by the additive-FFT remainder tree;
//!   Justesen inner map  s -> (s, beta*s);  one fresh output variable per code bit (N = 2qr).
//! Counts variables, checks the degree<=2 property, and checks the outputs against direct
//! field arithmetic (all x for m=6, random x otherwise). Also checks, for m=6, that the image
//! T is a Sidon set and computes the minimum distance of the code by enumeration.
use c_checks::{first_irreducible, Gf, Rng};
use std::env;

#[derive(Clone, Copy)]
enum G { Inp(usize), Xor(usize, usize), And(usize, usize), Copy(usize), Zero }
type Sig = Option<usize>; // None = constant 0

struct Slp { g: Vec<G>, deg: Vec<u8>, n_xor: usize, n_and: usize, n_copy: usize }
impl Slp {
    fn new() -> Self { Slp { g: vec![], deg: vec![], n_xor: 0, n_and: 0, n_copy: 0 } }
    fn inp(&mut self, i: usize) -> Sig { self.g.push(G::Inp(i)); self.deg.push(1); Some(self.g.len() - 1) }
    fn xor(&mut self, a: Sig, b: Sig) -> Sig {
        match (a, b) { (None, x) | (x, None) => x, (Some(p), Some(q)) => {
            if p == q { return None; }
            self.g.push(G::Xor(p, q)); self.deg.push(self.deg[p].max(self.deg[q])); self.n_xor += 1; Some(self.g.len() - 1) } }
    }
    fn and(&mut self, a: Sig, b: Sig) -> Sig {
        match (a, b) { (None, _) | (_, None) => None, (Some(p), Some(q)) => {
            self.g.push(G::And(p, q)); let d = self.deg[p] + self.deg[q]; self.deg.push(d); self.n_and += 1; Some(self.g.len() - 1) } }
    }
    /// fresh output variable equal to a (or forced to 0)
    fn out(&mut self, a: Sig) -> usize {
        match a { None => { self.g.push(G::Zero); self.deg.push(0); } Some(p) => { self.g.push(G::Copy(p)); self.deg.push(self.deg[p]); } }
        self.n_copy += 1; self.g.len() - 1
    }
    fn eval(&self, inputs: &[bool]) -> Vec<bool> {
        let mut v = vec![false; self.g.len()];
        for (i, g) in self.g.iter().enumerate() {
            v[i] = match *g { G::Inp(k) => inputs[k], G::Xor(a, b) => v[a] ^ v[b], G::And(a, b) => v[a] & v[b], G::Copy(a) => v[a], G::Zero => false };
        }
        v
    }
}

fn karatsuba(s: &mut Slp, a: &[Sig], b: &[Sig]) -> Vec<Sig> {
    let n = a.len(); // power of two, a.len()==b.len()
    if n == 1 { return vec![s.and(a[0], b[0])]; }
    let k = n / 2;
    let p0 = karatsuba(s, &a[..k], &b[..k]);
    let p2 = karatsuba(s, &a[k..], &b[k..]);
    let sa: Vec<Sig> = (0..k).map(|i| s.xor(a[i], a[k + i])).collect();
    let sb: Vec<Sig> = (0..k).map(|i| s.xor(b[i], b[k + i])).collect();
    let p1 = karatsuba(s, &sa, &sb);
    let mid: Vec<Sig> = (0..2 * k - 1).map(|i| { let t = s.xor(p1[i], p0[i]); s.xor(t, p2[i]) }).collect();
    let mut c: Vec<Sig> = vec![None; 2 * n - 1];
    for i in 0..2 * k - 1 { c[i] = s.xor(c[i], p0[i]); }
    for i in 0..2 * k - 1 { c[k + i] = s.xor(c[k + i], mid[i]); }
    for i in 0..2 * k - 1 { c[2 * k + i] = s.xor(c[2 * k + i], p2[i]); }
    c
}

/// reduce a polynomial (len <= 2m-1) modulo X^m + X^{m/2} + 1, downward, in place
fn reduce_tri(s: &mut Slp, c: &mut Vec<Sig>, m: usize) -> Vec<Sig> {
    for k in (m..c.len()).rev() { let t = c[k]; c[k - m / 2] = s.xor(c[k - m / 2], t); c[k - m] = s.xor(c[k - m], t); c[k] = None; }
    c[..m].to_vec()
}

fn mulconst(s: &mut Slp, f: &Gf, cst: u64, v: &[Sig]) -> Vec<Sig> {
    // out = cst * (sum_i v_i T^i): column i of the matrix is cst*T^i
    let r = f.r as usize;
    let cols: Vec<u64> = (0..r).map(|i| f.mul(cst, 1u64 << i)).collect();
    (0..r).map(|row| { let mut acc: Sig = None; for i in 0..r { if cols[i] >> row & 1 == 1 { acc = s.xor(acc, v[i]); } } acc }).collect()
}
fn addv(s: &mut Slp, a: &[Sig], b: &[Sig]) -> Vec<Sig> { a.iter().zip(b).map(|(&x, &y)| s.xor(x, y)).collect() }

// polynomials over GF(q) with u64 coefficients
fn pmul(f: &Gf, a: &[u64], b: &[u64]) -> Vec<u64> { let mut c = vec![0u64; a.len() + b.len() - 1]; for i in 0..a.len() { for j in 0..b.len() { c[i + j] ^= f.mul(a[i], b[j]); } } c }
fn peval(f: &Gf, a: &[u64], x: u64) -> u64 { let mut acc = 0; for &co in a.iter().rev() { acc = f.mul(acc, x) ^ co; } acc }

fn main() {
    let args: Vec<String> = env::args().collect();
    let m: usize = args.get(1).map(|x| x.parse().unwrap()).unwrap_or(6);
    let trials: usize = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(200);
    assert!(m % 2 == 0);
    // big field GF(2^m) as u128 bit-vectors (m <= 120 for the direct check)
    let mut r = 1u32; while (r as usize) * (1usize << r) < 4 * m { r += 1; }
    let q = 1usize << r; let kk = (2 * m + r as usize - 1) / r as usize; assert!(kk <= q / 2);
    let fq = Gf { r, modp: first_irreducible(r) };
    let mut s = Slp::new();
    let x: Vec<Sig> = (0..m).map(|i| s.inp(i)).collect();
    let n_inputs = m;
    // y = x^2
    let mut sq: Vec<Sig> = vec![None; 2 * m - 1]; for i in 0..m { sq[2 * i] = x[i]; }
    let g0 = s.g.len(); let y = reduce_tri(&mut s, &mut sq, m); let g_sq = s.g.len() - g0;
    // Karatsuba x*y
    let mut p2 = 1usize; while p2 < m { p2 *= 2; }
    let mut xa = x.clone(); xa.resize(p2, None); let mut ya = y.clone(); ya.resize(p2, None);
    let g1 = s.g.len(); let mut prod = karatsuba(&mut s, &xa, &ya); prod.truncate(2 * m - 1); let g_kar = s.g.len() - g1;
    let g2 = s.g.len(); let z = reduce_tri(&mut s, &mut prod, m); let g_red = s.g.len() - g2;
    // message symbols
    let mut msg: Vec<Sig> = x.clone(); msg.extend(z.iter().cloned()); msg.resize(kk * r as usize, None);
    let mut coeffs: Vec<Vec<Sig>> = (0..q).map(|_| vec![None; r as usize]).collect();
    for j in 0..kk { for b in 0..r as usize { coeffs[j][b] = msg[j * r as usize + b]; } }
    // remainder tree. basis u_k = T^{k-1}; V_j = span(u_1..u_j) = polys of degree < j = integers < 2^j
    let g3 = s.g.len();
    // subspace polynomial L_j(Y) = prod_{a < 2^j} (Y - a), as coefficient vector
    let mut lpoly: Vec<Vec<u64>> = vec![vec![0, 1]];
    for j in 1..=r as usize { let mut p = vec![1u64]; for a in 0..(1u64 << j) { p = pmul(&fq, &p, &[a, 1]); } lpoly.push(p); let _ = j; }
    // node: (c, j, poly of len 2^j)  coset c + V_j with c in span(u_{j+1}..)
    let mut level: Vec<(u64, Vec<Vec<Sig>>)> = vec![(0, coeffs)];
    for j in (0..r as usize).rev() {
        let mut next = vec![];
        for (c, poly) in level.iter() {
            for &cc in &[*c, *c ^ (1u64 << j)] {
                // divisor M(Y) = L_j(Y) + L_j(cc), monic of degree 2^j
                let lj = &lpoly[j]; let ljc = peval(&fq, lj, cc);
                let mut div = lj.clone(); div[0] ^= ljc;
                let deg = 1usize << j;
                let mut rem: Vec<Vec<Sig>> = poly.clone();
                for k in (deg..rem.len()).rev() {
                    let top = rem[k].clone();
                    if top.iter().all(|t| t.is_none()) { continue; }
                    for t in 0..deg { if div[t] != 0 { let prod = if div[t] == 1 { top.clone() } else { mulconst(&mut s, &fq, div[t], &top) }; rem[k - deg + t] = addv(&mut s, &rem[k - deg + t], &prod); } }
                }
                rem.truncate(deg);
                next.push((cc, rem));
            }
        }
        level = next;
    }
    let g_rs = s.g.len() - g3;
    // leaves: value at beta = c ; Justesen inner (s, beta*s)
    let g4 = s.g.len();
    let mut outs_sig: Vec<(u64, Vec<Sig>)> = vec![];
    for (c, rem) in level.iter() { let v = rem[0].clone(); let bv = mulconst(&mut s, &fq, *c, &v); let mut w = v.clone(); w.extend(bv); outs_sig.push((*c, w)); }
    outs_sig.sort_by_key(|p| p.0);
    let g_inner = s.g.len() - g4;
    let outs: Vec<usize> = outs_sig.iter().flat_map(|(_, w)| w.clone()).collect::<Vec<Sig>>().into_iter().map(|a| s.out(a)).collect();
    let nn = 2 * q * r as usize; assert_eq!(outs.len(), nn);
    let n_vars = s.g.len();
    let maxdeg = *s.deg.iter().max().unwrap();
    println!("m={m} r={r} q={q} K={kk} N={nn}");
    println!("gates: square={g_sq} karatsuba={g_kar} reduce={g_red} rs_tree={g_rs} inner={g_inner} outputs={}", s.n_copy);
    println!("variables n = {n_vars} (inputs {n_inputs}); XOR={} AND={}; max degree in x = {maxdeg}", s.n_xor, s.n_and);
    let kar_bound = { let mut j = 0; while (1usize << j) < m { j += 1; } 7 * 3usize.pow(j) };
    let rs_bound = q * (r as usize).pow(3) * (r as usize + 1) / 2;
    println!("bounds: karatsuba <= 7*3^ceil(log2 m) = {kar_bound}; rs_tree <= q r^3 (r+1)/2 = {rs_bound}; inner <= q r(r-1) = {}", q * r as usize * (r as usize - 1));
    assert!(g_kar <= kar_bound && g_rs <= rs_bound && g_inner <= q * r as usize * (r as usize - 1) && g_sq <= 2 * (m - 1) && g_red <= 2 * (m - 1));
    let n_bound = m + 4 * (m - 1) + kar_bound + rs_bound + q * r as usize * (r as usize - 1) + nn;
    println!("n_bound(formula) = {n_bound}"); assert!(n_vars <= n_bound);
    assert!(maxdeg <= 2);
    // direct reference
    let modm: u128 = (1u128 << m) | (1u128 << (m / 2)) | 1;
    let mulm = |a: u128, b: u128| -> u128 { let mut res = 0u128; let mut a = a; let mut b = b; while b != 0 { if b & 1 == 1 { res ^= a; } b >>= 1; a <<= 1; if a >> m & 1 == 1 { a ^= modm; } } res };
    let reference = |xv: u128| -> Vec<bool> {
        let zv = mulm(xv, mulm(xv, xv));
        let mut bits: Vec<bool> = (0..m).map(|i| xv >> i & 1 == 1).collect(); bits.extend((0..m).map(|i| zv >> i & 1 == 1)); bits.resize(kk * r as usize, false);
        let co: Vec<u64> = (0..kk).map(|j| (0..r as usize).fold(0u64, |acc, b| acc | ((bits[j * r as usize + b] as u64) << b))).collect();
        let mut out = vec![];
        for beta in 0..q as u64 { let v = peval(&fq, &co, beta); let bv = fq.mul(beta, v); for b in 0..r { out.push(v >> b & 1 == 1); } for b in 0..r { out.push(bv >> b & 1 == 1); } }
        out
    };
    if m > 120 { println!("(m>120: no direct check, counts only)"); return; }
    let mut rng = Rng(0x9E3779B97F4A7C15 ^ m as u64);
    let all = m <= 16;
    let cnt = if all { 1usize << m } else { trials };
    let mut tset: Vec<Vec<bool>> = vec![];
    for t in 0..cnt {
        let xv: u128 = if all { t as u128 } else { (rng.next() as u128 | ((rng.next() as u128) << 64)) & ((1u128 << m) - 1) };
        let inp: Vec<bool> = (0..m).map(|i| xv >> i & 1 == 1).collect();
        let val = s.eval(&inp);
        let got: Vec<bool> = outs.iter().map(|&o| val[o]).collect();
        assert_eq!(got, reference(xv), "mismatch at x={xv}");
        if all { tset.push(got); }
    }
    println!("outputs match direct field arithmetic on {cnt} values of x ({})", if all { "all" } else { "random" });
    if all {
        // Sidon check and P2 distance on T, and minimum distance of the code by enumeration of messages
        let words: Vec<u128> = tset.iter().map(|w| w.iter().enumerate().fold(0u128, |a, (i, &b)| a | ((b as u128) << i))).collect();
        assert!(nn <= 128);
        let mut sums = std::collections::HashMap::new(); let mut sidon = true;
        for i in 0..words.len() { for j in i + 1..words.len() { if sums.insert(words[i] ^ words[j], (i, j)).is_some() { sidon = false; } } }
        println!("T Sidon: {sidon} (|T|={})", words.len());
        // code min distance: enumerate all 2^{K r} messages? K r = 2m rounded; enumerate 2^{2m} messages (x,z arbitrary)
        let mut dmin = usize::MAX;
        for msgv in 1u64..(1u64 << (2 * m)) {
            let bits: Vec<bool> = (0..kk * r as usize).map(|i| i < 2 * m && msgv >> i & 1 == 1).collect();
            let co: Vec<u64> = (0..kk).map(|j| (0..r as usize).fold(0u64, |acc, b| acc | ((bits[j * r as usize + b] as u64) << b))).collect();
            let mut wsum = 0; for beta in 0..q as u64 { let v = peval(&fq, &co, beta); wsum += v.count_ones() as usize + fq.mul(beta, v).count_ones() as usize; }
            dmin = dmin.min(wsum);
        }
        println!("code minimum distance (enumerated) d = {dmin}; N/d = {:.2}", nn as f64 / dmin as f64);
    }
}
