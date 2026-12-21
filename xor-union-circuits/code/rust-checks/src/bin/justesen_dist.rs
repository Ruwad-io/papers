//! Distance guarantee of the Justesen-type code used for the new 3-CNFs.
//! A nonzero codeword has at least D = q/2+1 nonzero positions; the inner words
//! (s, beta*s) at distinct positions are distinct nonzero words of F2^{2r}, so the
//! weight is at least W(D) = sum of the D smallest weights of nonzero words of F2^{2r}.
//! Prints, for each r, W(D), N = 2qr, a = ceil(W/2)-1 and ceil(N/a).
fn binom(n: u32, k: u32) -> u128 { let mut c: u128 = 1; for i in 0..k { c = c * (n - i) as u128 / (i + 1) as u128; } c }
fn main() {
    let mut worst = 0u128; let mut worst_w = 0u128;
    println!("r  q  D  W(D)  N  a  ceil(N/a)  W/N");
    for r in 4u32..=40 {
        let q: u128 = 1u128 << r;
        let d_pos: u128 = q / 2 + 1;
        let mut left = d_pos; let mut w_tot: u128 = 0; let mut w = 1u32;
        while left > 0 { let c = binom(2 * r, w); let take = c.min(left); w_tot += take * w as u128; left -= take; w += 1; }
        let n = 2 * q * r as u128;
        let a = (w_tot + 1) / 2 - 1; // ceil(W/2)-1
        let ratio = (n + a - 1) / a;
        if ratio > worst { worst = ratio; }
        // rewriting a fixed set of k = floor(W/2) visible coordinates (corollary cor:rewrite)
        let k = w_tot / 2; let aw = (w_tot - k + 1) / 2 - 1; let ratio_w = (n - k + aw - 1) / aw;
        if ratio_w > worst_w { worst_w = ratio_w; }
        println!("{r} {q} {d_pos} {w_tot} {n} {a} {ratio} {:.4}  | k={k} ceil((N-k)/a_W)={ratio_w}", w_tot as f64 / n as f64);
    }
    println!("max ceil(N/a) over 4<=r<=40: {worst}; max with k=floor(W/2) rewritten: {worst_w}");
    // analytic regime check: for r>=33, V(2r, floor(r/5)) <= q/4 (exact check up to 40)
    for r in 33u32..=40 { let w = r / 5; let v: u128 = (1..=w).map(|i| binom(2 * r, i)).sum(); assert!(v <= (1u128 << r) / 4, "r={r}"); }
    println!("V(2r,floor(r/5)) <= q/4 verified for 33<=r<=40 (entropy bound covers r>=33)");
}
