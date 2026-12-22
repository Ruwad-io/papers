// Float exploration: Lyapunov spectrum of the Gram map R on the rank-two attractor, and the range of
// det = s1 s2 - b^2 along the run. NOT a proof.
fn rmap(x: [f64; 3], a: f64, c: f64) -> [f64; 3] {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let (e1, e2) = (s1 - 1.0, s2 - 1.5);
    let (p, q, r, t) = (1.0 - a * e1, -a * c * e2, -a * c * e1, 1.0 - a * e2);
    [p * p * s1 + 2.0 * p * q * b + q * q * s2, r * r * s1 + 2.0 * r * t * b + t * t * s2, p * r * s1 + (p * t + q * r) * b + q * t * s2]
}
fn rjac(x: [f64; 3], a: f64, c: f64) -> [[f64; 3]; 3] {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let (e1, e2) = (s1 - 1.0, s2 - 1.5);
    let ac = a * c;
    let (p, q, r, t) = (1.0 - a * e1, -ac * e2, -ac * e1, 1.0 - a * e2);
    let (ps1qb, pbqs2, rs1tb, rbts2) = (p * s1 + q * b, p * b + q * s2, r * s1 + t * b, r * b + t * s2);
    [
        [p * p - 2.0 * a * ps1qb, q * q - 2.0 * ac * pbqs2, 2.0 * p * q],
        [r * r - 2.0 * ac * rs1tb, t * t - 2.0 * a * rbts2, 2.0 * r * t],
        [p * r - a * rs1tb - ac * ps1qb, q * t - a * pbqs2 - ac * rbts2, p * t + q * r],
    ]
}
fn main() {
    let c = 1.0 / 3.0;
    let (n0, n) = (2000usize, 200000usize);
    println!("alpha | Lyapunov exponents | min and max of s1 s2 - b^2 | bounding box of the run");
    for &a in &[0.88f64, 0.90, 0.93, 0.95, 0.96, 0.98] {
        let mut x = [1.2f64, 1.0, 0.3];
        let mut q = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0f64]]; // columns q[k]
        let mut le = [0.0f64; 3];
        let (mut dmin, mut dmax) = (f64::INFINITY, 0.0f64);
        let mut lo = [f64::INFINITY; 3];
        let mut hi = [f64::NEG_INFINITY; 3];
        for it in 0..n {
            if it >= n0 {
                let j = rjac(x, a, c);
                for k in 0..3 {
                    let v = q[k];
                    let mut w = [0.0; 3];
                    for i in 0..3 {
                        w[i] = j[i][0] * v[0] + j[i][1] * v[1] + j[i][2] * v[2];
                    }
                    for l in 0..k {
                        let d = w[0] * q[l][0] + w[1] * q[l][1] + w[2] * q[l][2];
                        for i in 0..3 {
                            w[i] -= d * q[l][i];
                        }
                    }
                    let nr = (w[0] * w[0] + w[1] * w[1] + w[2] * w[2]).sqrt();
                    le[k] += nr.ln();
                    q[k] = [w[0] / nr, w[1] / nr, w[2] / nr];
                }
            }
            x = rmap(x, a, c);
            if it >= n0 {
                let d = x[0] * x[1] - x[2] * x[2];
                dmin = dmin.min(d);
                dmax = dmax.max(d);
                for i in 0..3 {
                    lo[i] = lo[i].min(x[i]);
                    hi[i] = hi[i].max(x[i]);
                }
            }
        }
        let m = (n - n0) as f64;
        println!("{:.2} | {:.3} {:.3} {:.3} | {:.3} {:.3} | {:.3?} {:.3?}", a, le[0] / m, le[1] / m, le[2] / m, dmin, dmax, lo, hi);
    }
}
