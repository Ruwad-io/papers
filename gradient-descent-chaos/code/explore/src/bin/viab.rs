// Float exploration: largest set D of grid cells in (r1,r2)=(|Ux1|,|Ux2|) such that, for every
// correlation rho in [-1,1], the image norms stay in D. Sampling only. NOT a proof.
fn img(r1: f64, r2: f64, rho: f64, a: f64, c: f64) -> (f64, f64) {
    let (s1, s2, b) = (r1 * r1, r2 * r2, rho * r1 * r2);
    let (e1, e2) = (s1 - 1.0, s2 - 1.5);
    let (p, q, r, t) = (1.0 - a * e1, -a * c * e2, -a * c * e1, 1.0 - a * e2);
    let n1 = p * p * s1 + 2.0 * p * q * b + q * q * s2; let n2 = r * r * s1 + 2.0 * r * t * b + t * t * s2;
    (n1.max(0.0).sqrt(), n2.max(0.0).sqrt())
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let a: f64 = args[1].parse().unwrap(); let c: f64 = args[2].parse().unwrap();
    let n: usize = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(100);
    let (m1, m2) = (2.0f64, 2.0f64); let ns = 5; let nr = 9;
    let mut alive = vec![true; n * n];
    let idx = |x: f64, m: f64| -> Option<usize> { if x < 0.0 || x >= m { None } else { Some(((x / m) * n as f64) as usize) } };
    loop {
        let mut removed = 0;
        for i in 0..n { for j in 0..n { if !alive[i * n + j] { continue; }
            let mut ok = true;
            'o: for u in 0..=ns { for v in 0..=ns { for w in 0..=nr {
                let r1 = (i as f64 + u as f64 / ns as f64) * m1 / n as f64; let r2 = (j as f64 + v as f64 / ns as f64) * m2 / n as f64;
                let rho = -1.0 + 2.0 * w as f64 / nr as f64;
                let (x, y) = img(r1, r2, rho, a, c);
                match (idx(x, m1), idx(y, m2)) { (Some(k), Some(l)) if alive[k * n + l] => {}, _ => { ok = false; break 'o; } }
            } } }
            if !ok { alive[i * n + j] = false; removed += 1; }
        } }
        if removed == 0 { break; }
    }
    let cnt = alive.iter().filter(|&&x| x).count();
    println!("alpha={} c={} grid {}: {} cells alive ({:.1}% of [0,2]^2)", a, c, n, cnt, 100.0 * cnt as f64 / (n * n) as f64);
    let step = n / 50;
    for j in (0..n).rev().step_by(step) { let mut l = String::new(); for i in (0..n).step_by(step) { l.push(if alive[i * n + j] { '#' } else { '.' }); } println!("{}", l); }
}
