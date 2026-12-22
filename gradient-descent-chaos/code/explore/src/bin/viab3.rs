// Float exploration: largest forward-invariant union of grid cells for the Gram map (width >= 2)
// in coordinates (r1, r2, rho). Sampling only. NOT a proof.
fn img(r1: f64, r2: f64, rho: f64, a: f64, c: f64) -> (f64, f64, f64) {
    let (s1, s2, b) = (r1 * r1, r2 * r2, rho * r1 * r2);
    let (e1, e2) = (s1 - 1.0, s2 - 1.5);
    let (p, q, r, t) = (1.0 - a * e1, -a * c * e2, -a * c * e1, 1.0 - a * e2);
    let n1 = (p * p * s1 + 2.0 * p * q * b + q * q * s2).max(0.0); let n2 = (r * r * s1 + 2.0 * r * t * b + t * t * s2).max(0.0);
    let nb = p * r * s1 + (p * t + q * r) * b + q * t * s2;
    let d = (n1 * n2).sqrt();
    (n1.sqrt(), n2.sqrt(), if d > 1e-12 { (nb / d).clamp(-1.0, 1.0) } else { f64::NAN })
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let a: f64 = args[1].parse().unwrap(); let c: f64 = args[2].parse().unwrap();
    let n: usize = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(80);
    let nz: usize = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(40);
    let m = 2.0f64; let ns = 3;
    let mut alive = vec![true; n * n * nz];
    let idx = |x: f64| -> Option<usize> { if x < 0.0 || x >= m { None } else { Some(((x / m) * n as f64) as usize) } };
    let mut pass = 0;
    loop {
        let mut removed = 0; pass += 1;
        for i in 0..n { for j in 0..n { for k in 0..nz { if !alive[(i * n + j) * nz + k] { continue; }
            let mut ok = true;
            'o: for u in 0..=ns { for v in 0..=ns { for w in 0..=ns {
                let r1 = (i as f64 + u as f64 / ns as f64) * m / n as f64; let r2 = (j as f64 + v as f64 / ns as f64) * m / n as f64;
                let rho = -1.0 + 2.0 * (k as f64 + w as f64 / ns as f64) / nz as f64;
                let (x, y, z) = img(r1, r2, rho, a, c);
                let (ki, kj) = match (idx(x), idx(y)) { (Some(ki), Some(kj)) => (ki, kj), _ => { ok = false; break 'o; } };
                if z.is_nan() { // any rho possible: require some cell alive (lenient in float test)
                    continue;
                }
                let kk = (((z + 1.0) / 2.0 * nz as f64) as usize).min(nz - 1);
                if !alive[(ki * n + kj) * nz + kk] { ok = false; break 'o; }
            } } }
            if !ok { alive[(i * n + j) * nz + k] = false; removed += 1; }
        } } }
        if removed == 0 { break; }
    }
    let cnt = alive.iter().filter(|&&x| x).count();
    println!("alpha={} c={} grid {}x{}x{}: {} cells alive ({:.1}%), {} passes", a, c, n, n, nz, cnt, 100.0 * cnt as f64 / (n * n * nz) as f64, pass);
    // slices
    for &k in &[0usize, nz / 4, nz / 2, 3 * nz / 4, nz - 1] {
        println!("slice rho ~ {:.2}", -1.0 + 2.0 * (k as f64 + 0.5) / nz as f64);
        let step = (n / 40).max(1);
        for j in (0..n).rev().step_by(step) { let mut l = String::new(); for i in (0..n).step_by(step) { l.push(if alive[(i * n + j) * nz + k] { '#' } else { '.' }); } println!("{}", l); }
    }
}
