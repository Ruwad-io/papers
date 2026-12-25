// Float exploration: largest forward-invariant union of grid cells for the one-neuron map (sampling). NOT a proof.
fn f(p: [f64; 2], a: f64, c: f64) -> [f64; 2] {
    let u1 = p[0] * p[0] * p[0] - p[0]; let u2 = p[1] * p[1] * p[1] - 1.5 * p[1];
    [p[0] - a * (u1 + c * u2), p[1] - a * (c * u1 + u2)]
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let a: f64 = args[1].parse().unwrap(); let c: f64 = args[2].parse().unwrap();
    let n: usize = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(200);
    let m = 2.0f64; let ns = 6;
    let mut alive = vec![true; n * n];
    let idx = |x: f64| -> Option<usize> { let t = (x + m) / (2.0 * m); if t < 0.0 || t >= 1.0 { None } else { Some((t * n as f64) as usize) } };
    loop {
        let mut removed = 0;
        for i in 0..n { for j in 0..n { if !alive[i * n + j] { continue; }
            let mut ok = true;
            'o: for u in 0..=ns { for v in 0..=ns {
                let p = [-m + (i as f64 + u as f64 / ns as f64) * 2.0 * m / n as f64, -m + (j as f64 + v as f64 / ns as f64) * 2.0 * m / n as f64];
                let q = f(p, a, c);
                match (idx(q[0]), idx(q[1])) { (Some(k), Some(l)) if alive[k * n + l] => {}, _ => { ok = false; break 'o; } }
            } }
            if !ok { alive[i * n + j] = false; removed += 1; }
        } }
        if removed == 0 { break; }
    }
    let cnt = alive.iter().filter(|&&x| x).count();
    println!("alpha={} c={} grid {}: {} cells alive ({:.1}% of [-2,2]^2)", a, c, n, cnt, 100.0 * cnt as f64 / (n * n) as f64);
    let step = n / 50;
    for j in (0..n).rev().step_by(step) { let mut l = String::new(); for i in (0..n).step_by(step) { l.push(if alive[i * n + j] { '#' } else { '.' }); } println!("{}", l); }
}
