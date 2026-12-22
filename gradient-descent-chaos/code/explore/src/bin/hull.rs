// Float exploration: smallest convex set in (s1,s2) containing a start box and invariant under the
// squared one-neuron dynamics with both sign choices. NOT a proof.
fn fs(s: [f64; 2], sg: f64, a: f64, c: f64) -> [f64; 2] {
    let p = [s[0].sqrt(), sg * s[1].sqrt()];
    let u1 = p[0] * p[0] * p[0] - p[0]; let u2 = p[1] * p[1] * p[1] - 1.5 * p[1];
    let q = [p[0] - a * (u1 + c * u2), p[1] - a * (c * u1 + u2)];
    [q[0] * q[0], q[1] * q[1]]
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let a: f64 = args[1].parse().unwrap(); let c: f64 = args[2].parse().unwrap();
    let b1: f64 = args[3].parse().unwrap(); let b2: f64 = args[4].parse().unwrap();
    let nd = 48; // directions in the upper half... all directions
    let dirs: Vec<[f64; 2]> = (0..nd).map(|k| { let t = 2.0 * std::f64::consts::PI * k as f64 / nd as f64; [t.cos(), t.sin()] }).collect();
    // support of start box [0,b1]x[0,b2]
    let mut h: Vec<f64> = dirs.iter().map(|u| u[0].max(0.0) * b1 + u[1].max(0.0) * b2).collect();
    let g = 500;
    for it in 0..200 {
        let mut hn = h.clone();
        // bounding box of D
        let x1 = h[0]; let x2 = h[nd / 4];
        if x1 > 8.0 || x2 > 8.0 { println!("blow-up at iteration {}", it); return; }
        for i in 0..=g { for j in 0..=g {
            let s = [x1 * i as f64 / g as f64, x2 * j as f64 / g as f64];
            if dirs.iter().zip(h.iter()).any(|(u, hh)| u[0] * s[0] + u[1] * s[1] > *hh + 1e-12) { continue; }
            for &sg in &[1.0, -1.0] {
                let t = fs(s, sg, a, c);
                for (k, u) in dirs.iter().enumerate() { let v = u[0] * t[0] + u[1] * t[1]; if v > hn[k] { hn[k] = v; } }
            }
        } }
        let ch: f64 = hn.iter().zip(h.iter()).map(|(x, y)| x - y).fold(0.0, f64::max);
        h = hn;
        if ch < 1e-9 { println!("stable after {} iterations: s1max={:.4} s2max={:.4}", it, h[0], h[nd / 4]);
            for (k, u) in dirs.iter().enumerate() { if u[0] >= -1e-9 && u[1] >= -1e-9 { println!("  u=({:.3},{:.3}) h={:.4}", u[0], u[1], h[k]); } }
            return; }
    }
    println!("not stabilised: s1max={:.4} s2max={:.4}", h[0], h[nd / 4]);
}
