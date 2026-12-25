// Float exploration: escape times over long runs. NOT a proof.
struct Rng(u64);
impl Rng { fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 } }
fn main() {
    let y = [1.0f64, 1.5];
    let n: u64 = 1_000_000;
    println!("alpha c | m=1: escaped/200, escape-time quantiles (max), min |p0| of escapees ; late escapes(>1000) | m=2 same");
    for &c in &[0.30f64, 1.0 / 3.0, 0.37] {
        for &a in &[0.90f64, 0.95, 1.00, 1.02, 1.04] {
            let mut rng = Rng(0x1234567 + (a * 1000.0) as u64 * 7919 + (c * 1000.0) as u64);
            // m=1
            let mut esc = vec![]; let mut late = 0; 
            for _ in 0..200 {
                let mut p = [2.4 * rng.u() - 1.2, 3.0 * rng.u() - 1.5];
                for k in 0..n {
                    let u1 = p[0] * p[0] * p[0] - y[0] * p[0]; let u2 = p[1] * p[1] * p[1] - y[1] * p[1];
                    p = [p[0] - a * (u1 + c * u2), p[1] - a * (c * u1 + u2)];
                    if p[0].abs() > 10.0 || p[1].abs() > 10.0 { esc.push(k); if k > 1000 { late += 1; } break; }
                }
            }
            esc.sort();
            let m1 = format!("{:3} max_t={:?} late={}", esc.len(), esc.last(), late);
            // m=2 via Gram
            let mut esc2 = vec![]; let mut late2 = 0;
            for _ in 0..200 {
                let v: Vec<f64> = (0..4).map(|_| 2.4 * rng.u() - 1.2).collect();
                let sq = (1.0 - c * c).sqrt();
                let v1 = [v[0], v[2]]; let v2 = [c * v[0] + sq * v[1], c * v[2] + sq * v[3]];
                let mut s = [v1[0] * v1[0] + v1[1] * v1[1], v2[0] * v2[0] + v2[1] * v2[1], v1[0] * v2[0] + v1[1] * v2[1]];
                for k in 0..n {
                    let e1 = s[0] - y[0]; let e2 = s[1] - y[1];
                    let (p, q, r, t) = (1.0 - a * e1, -a * c * e2, -a * c * e1, 1.0 - a * e2);
                    s = [p * p * s[0] + 2.0 * p * q * s[2] + q * q * s[1], r * r * s[0] + 2.0 * r * t * s[2] + t * t * s[1], p * r * s[0] + (p * t + q * r) * s[2] + q * t * s[1]];
                    if s[0] > 100.0 || s[1] > 100.0 { esc2.push(k); if k > 1000 { late2 += 1; } break; }
                }
            }
            esc2.sort();
            println!("{:.2} {:.3} | {} | {:3} max_t={:?} late={}", a, c, m1, esc2.len(), esc2.last(), late2);
        }
    }
}
