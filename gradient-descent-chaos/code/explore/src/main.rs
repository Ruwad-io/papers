// Exploration (floating point, NOT a proof): Gram map R for width m>=2 and one-neuron map F.
// State S=(s1,s2,b): s_i=|Ux_i|^2, b=<Ux1,Ux2>. V' = V N, N = I - alpha*diag(e) G applied columnwise:
// v_j' = v_j - alpha * sum_i e_i g_ij v_i.
fn step(s: [f64; 3], a: f64, c: f64, y: [f64; 2]) -> [f64; 3] {
    let (s1, s2, b) = (s[0], s[1], s[2]);
    let e1 = s1 - y[0];
    let e2 = s2 - y[1];
    // v1' = (1-a e1) v1 - a c e2 v2 ; v2' = -a c e1 v1 + (1-a e2) v2
    let (p, q, r, t) = (1.0 - a * e1, -a * c * e2, -a * c * e1, 1.0 - a * e2);
    [
        p * p * s1 + 2.0 * p * q * b + q * q * s2,
        r * r * s1 + 2.0 * r * t * b + t * t * s2,
        p * r * s1 + (p * t + q * r) * b + q * t * s2,
    ]
}
fn loss(s: [f64; 3], y: [f64; 2]) -> f64 { 0.25 * ((s[0] - y[0]).powi(2) + (s[1] - y[1]).powi(2)) }
struct Rng(u64);
impl Rng { fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 } }
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let c: f64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(1.0 / 3.0);
    let y = [1.0, 1.5];
    let mut rng = Rng(0x9E3779B97F4A7C15);
    println!("alpha  bounded/100  lyap(med)  rank2ratio(med)  s1max s2max  Lmin Lmax  [rank1: bounded lyap]");
    let mut ai = 60;
    while ai <= 130 {
        let a = ai as f64 / 100.0;
        let (mut nb, mut lys, mut rr) = (0, vec![], vec![]);
        let (mut m1, mut m2, mut lmin, mut lmax) = (0f64, 0f64, 1e9f64, 0f64);
        for _ in 0..100 {
            // random 2x2 V with entries in [-1.3,1.3]
            let v: Vec<f64> = (0..4).map(|_| 2.6 * rng.u() - 1.3).collect();
            // x1=(1,0), x2=(c, sqrt(1-c^2)) ; Ux_j
            let sq = (1.0 - c * c).sqrt();
            let v1 = [v[0], v[2]];
            let v2 = [c * v[0] + sq * v[1], c * v[2] + sq * v[3]];
            let mut s = [v1[0] * v1[0] + v1[1] * v1[1], v2[0] * v2[0] + v2[1] * v2[1], v1[0] * v2[0] + v1[1] * v2[1]];
            let mut d = [1e-9, 0.7e-9, -0.3e-9];
            let mut ly = 0.0; let mut ok = true; let n = 20000; let burn = 5000;
            for k in 0..n {
                let s2p = [s[0] + d[0], s[1] + d[1], s[2] + d[2]];
                let sn = step(s, a, c, y); let sp = step(s2p, a, c, y);
                let mut dn = [sp[0] - sn[0], sp[1] - sn[1], sp[2] - sn[2]];
                let nr = (dn[0] * dn[0] + dn[1] * dn[1] + dn[2] * dn[2]).sqrt();
                if !(nr.is_finite()) || sn[0].abs() > 1e6 { ok = false; break; }
                if k >= burn { ly += (nr / 1e-9).ln(); 
                    m1 = m1.max(sn[0]); m2 = m2.max(sn[1]); let l = loss(sn, y); lmin = lmin.min(l); lmax = lmax.max(l); }
                if nr > 0.0 { for i in 0..3 { dn[i] *= 1e-9 / nr; } } else { dn = [1e-9, 0.0, 0.0]; }
                d = dn; s = sn;
            }
            if ok { nb += 1; lys.push(ly / (n - burn) as f64); rr.push((s[0] * s[1] - s[2] * s[2]) / (s[0] * s[1] + 1e-300)); }
        }
        lys.sort_by(|x, y| x.partial_cmp(y).unwrap()); rr.sort_by(|x, y| x.partial_cmp(y).unwrap());
        let med = |v: &Vec<f64>| if v.is_empty() { f64::NAN } else { v[v.len() / 2] };
        // rank one: p in R^2
        let (mut nb1, mut ly1) = (0, vec![]);
        for _ in 0..100 {
            let mut p = [3.0 * rng.u() - 1.5, 3.0 * rng.u() - 1.5];
            let f = |p: [f64; 2]| { let u1 = p[0].powi(3) - y[0] * p[0]; let u2 = p[1].powi(3) - y[1] * p[1]; [p[0] - a * (u1 + c * u2), p[1] - a * (c * u1 + u2)] };
            let mut d = [1e-9, 0.6e-9]; let mut ly = 0.0; let mut ok = true; let n = 20000; let burn = 5000;
            for k in 0..n {
                let pn = f(p); let pp = f([p[0] + d[0], p[1] + d[1]]);
                let mut dn = [pp[0] - pn[0], pp[1] - pn[1]]; let nr = (dn[0] * dn[0] + dn[1] * dn[1]).sqrt();
                if !nr.is_finite() || pn[0].abs() > 1e3 { ok = false; break; }
                if k >= burn { ly += (nr / 1e-9).ln(); }
                if nr > 0.0 { dn[0] *= 1e-9 / nr; dn[1] *= 1e-9 / nr; } else { dn = [1e-9, 0.0]; }
                d = dn; p = pn;
            }
            if ok { nb1 += 1; ly1.push(ly / (n - burn) as f64); }
        }
        ly1.sort_by(|x, y| x.partial_cmp(y).unwrap());
        println!("{:.2}  {:3}  {:+.3} [{:+.3},{:+.3}]  {:.2e}  {:.3} {:.3}  {:.4} {:.4}  | {:3} {:+.3} [{:+.3},{:+.3}]", a, nb, med(&lys), lys.first().copied().unwrap_or(f64::NAN), lys.last().copied().unwrap_or(f64::NAN), med(&rr), m1, m2, lmin, lmax, nb1, med(&ly1), ly1.first().copied().unwrap_or(f64::NAN), ly1.last().copied().unwrap_or(f64::NAN));
        ai += 2;
    }
}
