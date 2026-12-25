//! Shared helpers: GF(2^r) arithmetic on u64 bit-vectors, rank over F2, a tiny PRNG.

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.0;
        x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    pub fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

/// Field GF(2^r) given by an irreducible polynomial `modp` of degree r (bit r set).
#[derive(Clone, Copy)]
pub struct Gf { pub r: u32, pub modp: u64 }
impl Gf {
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        let mut res = 0u64; let mut a = a; let mut b = b;
        while b != 0 {
            if b & 1 == 1 { res ^= a; }
            b >>= 1; a <<= 1;
            if a >> self.r & 1 == 1 { a ^= self.modp; }
        }
        res
    }
    pub fn pow(&self, a: u64, mut e: u64) -> u64 {
        let mut base = a; let mut res = 1u64;
        while e > 0 { if e & 1 == 1 { res = self.mul(res, base); } base = self.mul(base, base); e >>= 1; }
        res
    }
}

/// Is the polynomial p (degree r) irreducible over F2? (trial division, small r only)
pub fn irreducible(p: u64, r: u32) -> bool {
    fn pmod(mut a: u64, b: u64) -> u64 {
        let db = 63 - b.leading_zeros();
        while a != 0 && 63 - a.leading_zeros() >= db { let s = (63 - a.leading_zeros()) - db; a ^= b << s; }
        a
    }
    for d in 1..=r / 2 {
        for q in (1u64 << d)..(1u64 << (d + 1)) { if pmod(p, q) == 0 { return false; } }
    }
    true
}

pub fn first_irreducible(r: u32) -> u64 {
    for low in 0..(1u64 << r) { let p = (1u64 << r) | low; if low & 1 == 1 && irreducible(p, r) { return p; } }
    panic!("none")
}

/// Rank over F2 of a list of u128 vectors.
pub fn rank(vs: &[u128]) -> usize {
    let mut basis: Vec<u128> = Vec::new();
    for &v0 in vs {
        let mut v = v0;
        for &b in &basis { let hb = 127 - b.leading_zeros(); if v >> hb & 1 == 1 { v ^= b; } }
        if v != 0 {
            // keep basis reduced by leading bit, sorted descending
            basis.push(v);
            basis.sort_by(|a, b| b.cmp(a));
            // re-reduce to echelon form
            let mut nb: Vec<u128> = Vec::new();
            for &x0 in &basis { let mut x = x0; for &y in &nb { let hy = 127 - y.leading_zeros(); if x >> hy & 1 == 1 { x ^= y; } } if x != 0 { nb.push(x); nb.sort_by(|a, b| b.cmp(a)); } }
            basis = nb;
        }
    }
    basis.len()
}
