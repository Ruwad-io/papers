// Float exploration of the bounded set of the one-neuron map, in squared coordinates. NOT a proof.
fn f(p: [f64; 2], a: f64, c: f64) -> [f64; 2] {
    let u1 = p[0] * p[0] * p[0] - p[0]; let u2 = p[1] * p[1] * p[1] - 1.5 * p[1];
    [p[0] - a * (u1 + c * u2), p[1] - a * (c * u1 + u2)]
}
fn bounded(mut p: [f64; 2], a: f64, c: f64, n: usize) -> bool {
    for _ in 0..n { p = f(p, a, c); if p[0].abs() > 10.0 || p[1].abs() > 10.0 { return false; } }
    true
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let a: f64 = args[1].parse().unwrap(); let c: f64 = args[2].parse().unwrap();
    let (n1, n2) = (64usize, 40usize); let (m1, m2) = (3.2f64, 4.0f64);
    println!("alpha={} c={} ; rows: s2 from {} down to 0 ; cols: s1 from 0 to {} ; '#': both signs bounded, '+': only same sign, '-': only opposite sign", a, c, m2, m1);
    for j in (0..n2).rev() {
        let mut line = String::new();
        for i in 0..n1 {
            let s1 = (i as f64 + 0.5) * m1 / n1 as f64; let s2 = (j as f64 + 0.5) * m2 / n2 as f64;
            let bp = bounded([s1.sqrt(), s2.sqrt()], a, c, 4000); let bm = bounded([s1.sqrt(), -s2.sqrt()], a, c, 4000);
            line.push(match (bp, bm) { (true, true) => '#', (true, false) => '+', (false, true) => '-', _ => '.' });
        }
        println!("{}", line);
    }
}
