// Standalone exact audit of the step-size/angle rectangle C' for two-example
// quadratic regression. No dynacert call: every decision uses BigRational.
//
// Model on the invariant rank-one plane (unit inputs, cosine c, labels 1, 3/2,
// step alpha):
//   F(p) = p - alpha [[1,c],[c,1]] (p1^3 - p1, p2^3 - 3/2 p2).
// Each leaf gives charts P(z,s) = c + M (z1,z2,s1,s2), z,s in [-1,1]^2, where
// rows 2,3 are the parameters alpha = c2 + m22 s1, c = c3 + m33 s2 (common to
// all charts of the leaf). Checked here:
//  (1) exact tiling of [1,6/5]x[3/10,37/100] by the leaf rectangles;
//  (2) chart structure, invertible state block, parameter image contains leaf;
//  (3) pairwise disjointness of the 4D chart images (hence of the state
//      parallelograms at every common parameter value), by a face normal;
//  (4) for every edge i->j and state axis k a sign s with
//        s*sigma*H_k(z,s) > 1  on the face z_k = sigma, sigma = +-1,
//      H = P_j^{-1} F P_i, uniformly in the free state coordinate and both
//      parameters, by tensor Bernstein expansion with de Casteljau subdivision;
//  (5) the entropy bound for the three graph lengths;
//  (6) (diagnostic, not needed for the theorem) exact Bernstein enclosures of
//      the training loss on each chart and a search for a separating threshold.
use num_rational::BigRational as Q;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value};

fn q(s: &str) -> Q {
    s.parse().unwrap()
}
fn qi(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn read(v: &Value) -> Q {
    q(v.as_str().unwrap())
}

// ---------- dense multivariate polynomials on [-1,1]^n ----------
#[derive(Clone, Debug)]
struct Poly {
    deg: Vec<usize>,
    c: Vec<Q>,
}
impl Poly {
    fn len(deg: &[usize]) -> usize {
        deg.iter().map(|d| d + 1).product()
    }
    fn zero(deg: Vec<usize>) -> Self {
        let n = Self::len(&deg);
        Poly { deg, c: vec![Q::zero(); n] }
    }
    fn idx(&self, e: &[usize]) -> usize {
        let mut i = 0;
        for (k, d) in self.deg.iter().enumerate() {
            i = i * (d + 1) + e[k];
        }
        i
    }
    fn exps(deg: &[usize], mut i: usize) -> Vec<usize> {
        let mut e = vec![0; deg.len()];
        for k in (0..deg.len()).rev() {
            e[k] = i % (deg[k] + 1);
            i /= deg[k] + 1;
        }
        e
    }
    // constant + sum coef_v x_v
    fn affine(nv: usize, k0: &Q, lin: &[Q]) -> Self {
        let mut deg = vec![0; nv];
        for v in 0..nv {
            if !lin[v].is_zero() {
                deg[v] = 1;
            }
        }
        let mut p = Poly::zero(deg);
        p.c[0] = k0.clone();
        for v in 0..nv {
            if !lin[v].is_zero() {
                let mut e = vec![0; nv];
                e[v] = 1;
                let i = p.idx(&e);
                p.c[i] = lin[v].clone();
            }
        }
        p
    }
    fn constant(nv: usize, k: &Q) -> Self {
        Poly::affine(nv, k, &vec![Q::zero(); nv])
    }
    fn widen(&self, deg: &[usize]) -> Self {
        let mut p = Poly::zero(deg.to_vec());
        for i in 0..self.c.len() {
            if !self.c[i].is_zero() {
                let e = Self::exps(&self.deg, i);
                let j = p.idx(&e);
                p.c[j] = self.c[i].clone();
            }
        }
        p
    }
    fn add(&self, o: &Poly) -> Poly {
        let deg: Vec<usize> = self.deg.iter().zip(&o.deg).map(|(a, b)| *a.max(b)).collect();
        let mut a = self.widen(&deg);
        let b = o.widen(&deg);
        for i in 0..a.c.len() {
            a.c[i] += &b.c[i];
        }
        a
    }
    fn scale(&self, k: &Q) -> Poly {
        Poly { deg: self.deg.clone(), c: self.c.iter().map(|x| x * k).collect() }
    }
    fn sub(&self, o: &Poly) -> Poly {
        self.add(&o.scale(&qi(-1)))
    }
    fn mul(&self, o: &Poly) -> Poly {
        let deg: Vec<usize> = self.deg.iter().zip(&o.deg).map(|(a, b)| a + b).collect();
        let mut p = Poly::zero(deg);
        for i in 0..self.c.len() {
            if self.c[i].is_zero() {
                continue;
            }
            let ei = Self::exps(&self.deg, i);
            for j in 0..o.c.len() {
                if o.c[j].is_zero() {
                    continue;
                }
                let ej = Self::exps(&o.deg, j);
                let e: Vec<usize> = ei.iter().zip(&ej).map(|(a, b)| a + b).collect();
                let k = p.idx(&e);
                p.c[k] += &self.c[i] * &o.c[j];
            }
        }
        p
    }
}

fn binom(n: usize, k: usize) -> Q {
    let mut r = qi(1);
    for i in 0..k {
        r = r * qi((n - i) as i64) / qi((i + 1) as i64);
    }
    r
}

// Apply a 1D linear map to every fibre along axis `ax` of a tensor.
fn along(deg: &[usize], c: &mut [Q], ax: usize, f: &dyn Fn(&[Q]) -> Vec<Q>) {
    let n = deg[ax] + 1;
    let stride: usize = deg[ax + 1..].iter().map(|d| d + 1).product();
    let total = c.len();
    let block = n * stride;
    for base in (0..total).step_by(block) {
        for off in 0..stride {
            let fib: Vec<Q> = (0..n).map(|j| c[base + off + j * stride].clone()).collect();
            let out = f(&fib);
            for j in 0..n {
                c[base + off + j * stride] = out[j].clone();
            }
        }
    }
}

// Monomials in x in [-1,1] -> Bernstein coefficients in u in [0,1], x = 2u-1.
fn to_bernstein(p: &Poly) -> Vec<Q> {
    let mut c = p.c.clone();
    for ax in 0..p.deg.len() {
        let n = p.deg[ax];
        along(&p.deg, &mut c, ax, &|a: &[Q]| {
            // sum a_j (2u-1)^j  -> monomials in u
            let mut m = vec![Q::zero(); n + 1];
            for j in 0..=n {
                if a[j].is_zero() {
                    continue;
                }
                for i in 0..=j {
                    let sgn = if (j - i) % 2 == 0 { 1 } else { -1 };
                    m[i] += &a[j] * binom(j, i) * qi(1i64 << i) * qi(sgn);
                }
            }
            (0..=n)
                .map(|i| {
                    let mut s = Q::zero();
                    for j in 0..=i {
                        s += binom(i, j) / binom(n, j) * &m[j];
                    }
                    s
                })
                .collect()
        });
    }
    c
}

fn casteljau(deg: &[usize], c: &[Q], ax: usize) -> (Vec<Q>, Vec<Q>) {
    let n = deg[ax];
    let mut lo = c.to_vec();
    let mut hi = c.to_vec();
    along(deg, &mut lo, ax, &|b: &[Q]| {
        let mut w = b.to_vec();
        let mut out = vec![w[0].clone()];
        for r in 1..=n {
            for i in 0..=n - r {
                w[i] = (&w[i] + &w[i + 1]) / qi(2);
            }
            out.push(w[0].clone());
        }
        out
    });
    along(deg, &mut hi, ax, &|b: &[Q]| {
        let mut w = b.to_vec();
        let mut out = vec![w[n].clone()];
        for r in 1..=n {
            for i in 0..=n - r {
                w[i] = (&w[i] + &w[i + 1]) / qi(2);
            }
            out.push(w[n - r].clone());
        }
        out.reverse();
        out
    });
    (lo, hi)
}

fn is_corner(deg: &[usize], i: usize) -> bool {
    Poly::exps(deg, i).iter().zip(deg).all(|(e, d)| *e == 0 || e == d)
}

// Prove b > 0 on the box. Returns (min final coefficient, number of cells).
fn prove_pos(deg: &[usize], c: Vec<Q>, depth: usize, maxd: usize) -> Option<(Q, usize)> {
    let mn = c.iter().min().unwrap().clone();
    if mn > Q::zero() {
        return Some((mn, 1));
    }
    for i in 0..c.len() {
        if is_corner(deg, i) && c[i] <= Q::zero() {
            return None; // a true value is nonpositive
        }
    }
    if depth >= maxd {
        return None;
    }
    // split along the axis of largest degree first, cycling
    let axes: Vec<usize> = (0..deg.len()).filter(|a| deg[*a] > 0).collect();
    let ax = axes[depth % axes.len()];
    let (lo, hi) = casteljau(deg, &c, ax);
    let a = prove_pos(deg, lo, depth + 1, maxd)?;
    let b = prove_pos(deg, hi, depth + 1, maxd)?;
    Some((a.0.min(b.0), a.1 + b.1))
}

// ---------- charts ----------
struct Chart {
    c: Vec<Q>,
    m: Vec<Vec<Q>>,
    inv: [[Q; 2]; 2],
}
impl Chart {
    fn new(x: &Value) -> Self {
        let c: Vec<Q> = (0..4).map(|i| read(&x["c"][i])).collect();
        let m: Vec<Vec<Q>> = (0..4).map(|i| (0..4).map(|j| read(&x["m"][i][j])).collect()).collect();
        let d = &m[0][0] * &m[1][1] - &m[0][1] * &m[1][0];
        assert!(!d.is_zero(), "singular state block");
        let inv = [
            [&m[1][1] / &d, -&m[0][1] / &d],
            [-&m[1][0] / &d, &m[0][0] / &d],
        ];
        Chart { c, m, inv }
    }
}

fn structure(v: &Value, counts: &mut [usize; 7]) -> [Q; 4] {
    assert_eq!(v["task"], "verify");
    let f = &v["family"];
    assert_eq!(f["dim"], 2);
    assert_eq!(
        f["components"],
        json!([
            [[[1,0,0,0,0,0],"1"],[[3,0,1,0,0,0],"-1"],[[1,0,1,0,1,0],"1"],[[0,3,1,1,0,0],"-1"],[[0,1,1,1,0,1],"1"]],
            [[[0,1,0,0,0,0],"1"],[[3,0,1,1,0,0],"-1"],[[1,0,1,1,1,0],"1"],[[0,3,1,0,0,0],"-1"],[[0,1,1,0,0,1],"1"]]
        ])
    );
    let p = &f["params"];
    assert_eq!(p[2], json!(["1", "1"]));
    assert_eq!(p[3], json!(["3/2", "3/2"]));
    let rect: [Q; 4] = std::array::from_fn(|i| read(&p[i / 2][i % 2]));
    let [a, b, c, d] = &rect;
    assert!(q("1") <= *a && a < b && *b <= q("6/5") && q("3/10") <= *c && c < d && *d <= q("37/100"));
    let charts = v["charts"].as_array().unwrap();
    let n = charts.len();
    assert!((4..=6).contains(&n));
    let mut edges = vec![[0, 0]];
    edges.extend((0..n).map(|i| [i, (i + 1) % n]));
    assert_eq!(v["edges"], json!(edges));
    counts[n] += 1;
    for ch in charts {
        assert_eq!(ch["u"], 2);
        assert_eq!(ch["fibre"], 2);
        for i in 2..4 {
            for j in 0..4 {
                if i != j {
                    assert_eq!(read(&ch["m"][i][j]), qi(0));
                }
            }
            let t = read(&ch["c"][i]);
            let w = read(&ch["m"][i][i]);
            assert!(w > qi(0));
            assert!(&t - &w <= rect[2 * i - 4] && &t + &w >= rect[2 * i - 3]);
            assert_eq!(ch["c"][i], charts[0]["c"][i]);
            assert_eq!(ch["m"][i][i], charts[0]["m"][i][i]);
        }
    }
    rect
}

// state coordinates of chart b's point (z,s) in chart a; affine in (z1,z2,s1,s2)
fn coords_in(a: &Chart, b: &Chart, z: [i64; 4]) -> [Q; 2] {
    let x: Vec<Q> = (0..2)
        .map(|r| {
            let mut s = b.c[r].clone();
            for j in 0..4 {
                s += &b.m[r][j] * qi(z[j]);
            }
            s - &a.c[r] - &a.m[r][2] * qi(z[2]) - &a.m[r][3] * qi(z[3])
        })
        .collect();
    std::array::from_fn(|i| &a.inv[i][0] * &x[0] + &a.inv[i][1] * &x[1])
}

fn separated(a: &Chart, b: &Chart) -> Option<Q> {
    let mut best: Option<Q> = None;
    for (x, y) in [(a, b), (b, a)] {
        for i in 0..2 {
            for sg in [-1i64, 1] {
                let mut worst: Option<Q> = None;
                for mask in 0..16 {
                    let z: [i64; 4] = std::array::from_fn(|k| if mask >> k & 1 == 1 { 1 } else { -1 });
                    let w = qi(sg) * &coords_in(x, y, z)[i] - qi(1);
                    worst = Some(match worst { None => w, Some(o) => o.min(w) });
                }
                let w = worst.unwrap();
                best = Some(match best { None => w, Some(o) => o.max(w) });
            }
        }
    }
    best.filter(|b| *b > qi(0))
}

// H_k on face z_k = sigma as a polynomial in (t, s1, s2), t the free state coordinate.
fn face_poly(ci: &Chart, cj: &Chart, k: usize, sigma: i64) -> [Poly; 2] {
    let nv = 3;
    let state = |r: usize| {
        let k0 = &ci.c[r] + &ci.m[r][k] * qi(sigma);
        Poly::affine(nv, &k0, &[ci.m[r][1 - k].clone(), ci.m[r][2].clone(), ci.m[r][3].clone()])
    };
    let p1 = state(0);
    let p2 = state(1);
    let al = Poly::affine(nv, &ci.c[2], &[qi(0), ci.m[2][2].clone(), qi(0)]);
    let ga = Poly::affine(nv, &ci.c[3], &[qi(0), qi(0), ci.m[3][3].clone()]);
    let g1 = p1.mul(&p1).mul(&p1).sub(&p1);
    let g2 = p2.mul(&p2).mul(&p2).sub(&p2.scale(&q("3/2")));
    let ag = al.mul(&ga);
    let f1 = p1.sub(&al.mul(&g1)).sub(&ag.mul(&g2));
    let f2 = p2.sub(&ag.mul(&g1)).sub(&al.mul(&g2));
    // subtract target center and target parameter columns (same s)
    let w: Vec<Poly> = [f1, f2]
        .iter()
        .enumerate()
        .map(|(r, f)| {
            let lin = Poly::affine(nv, &cj.c[r], &[qi(0), cj.m[r][2].clone(), cj.m[r][3].clone()]);
            f.sub(&lin)
        })
        .collect();
    std::array::from_fn(|i| w[0].scale(&cj.inv[i][0]).add(&w[1].scale(&cj.inv[i][1])))
}

fn loss_enclosure(ch: &Chart) -> (Q, Q) {
    let nv = 4;
    let p = |r: usize| Poly::affine(nv, &ch.c[r], &(0..4).map(|j| ch.m[r][j].clone()).collect::<Vec<_>>());
    let p1 = p(0);
    let p2 = p(1);
    let one = Poly::constant(nv, &qi(1));
    let a = p1.mul(&p1).sub(&one);
    let b = p2.mul(&p2).sub(&one.scale(&q("3/2")));
    let l = a.mul(&a).add(&b.mul(&b)).scale(&q("1/4"));
    let bern = to_bernstein(&l);
    (bern.iter().min().unwrap().clone(), bern.iter().max().unwrap().clone())
}

fn entropy() {
    for (n, lo) in [(4u32, 1380277), (5, 1324717), (6, 1285199)] {
        let x = q(&format!("{lo}/1000000"));
        let y = &x + q("1/1000000");
        assert!(x.pow(n as i32 - 1) * (&x - qi(1)) < qi(1) && y.pow(n as i32 - 1) * (&y - qi(1)) > qi(1));
        let t = (&x - qi(1)) / (&x + qi(1));
        let bound = qi(2) * (&t + t.pow(3) / qi(3) + t.pow(5) / qi(5));
        assert!(bound > q("2509/10000"));
        println!("cycle length {n}: {x} < rho < {y}, log rho > {:.7} > 0.2509", bound.to_f64().unwrap());
    }
}

fn tiling(rects: &[[Q; 4]]) -> bool {
    let mut xs = vec![q("1"), q("6/5")];
    for r in rects {
        xs.extend_from_slice(&r[..2]);
    }
    xs.sort();
    xs.dedup();
    let mut bad = 0;
    let mut area = qi(0);
    for x in xs.windows(2) {
        let mut spans: Vec<(Q, Q)> = rects
            .iter()
            .filter(|r| r[0] <= x[0] && x[1] <= r[1])
            .map(|r| (r[2].clone(), r[3].clone()))
            .collect();
        spans.sort();
        let mut last = q("3/10");
        spans.push((q("37/100"), q("37/100")));
        for (c, d) in spans {
            if c > last {
                println!("GAP strip ({},{}) c in ({last},{c})", x[0], x[1]);
                bad += 1;
            }
            if c < last {
                bad += 1;
            }
            last = last.max(d.clone());
            area += (&x[1] - &x[0]) * (d - c);
        }
    }
    println!("tiling: area with multiplicity {area}, defects {bad}");
    bad == 0 && area == q("7/500")
}

fn main() {
    let file = std::env::args().nth(1).unwrap_or_else(|| "rectangle.json".into());
    let maxd: usize = std::env::args().nth(2).map(|s| s.parse().unwrap()).unwrap_or(9);
    let leaves: Vec<Value> = serde_json::from_slice(&std::fs::read(&file).unwrap()).unwrap();
    entropy();
    let mut counts = [0; 7];
    let rects: Vec<[Q; 4]> = leaves.iter().map(|l| structure(l, &mut counts)).collect();
    println!("{} leaves: cycle length 4: {}, 5: {}, 6: {}", rects.len(), counts[4], counts[5], counts[6]);
    if !tiling(&rects) {
        println!("FAIL tiling");
        std::process::exit(1);
    }
    let mut min_sep: Option<Q> = None;
    let mut min_face: Option<Q> = None;
    let mut cells = 0usize;
    let mut faces = 0usize;
    let mut fails = 0usize;
    let mut excursion_ok = 0usize;
    let mut loss_lines = vec![];
    let (mut gmax_low, mut gmin_high) = (None::<Q>, None::<Q>);
    for (li, leaf) in leaves.iter().enumerate() {
        let charts: Vec<Chart> = leaf["charts"].as_array().unwrap().iter().map(Chart::new).collect();
        let n = charts.len();
        for a in 0..n {
            for b in a + 1..n {
                match separated(&charts[a], &charts[b]) {
                    Some(m) => min_sep = Some(match min_sep { None => m, Some(o) => o.min(m) }),
                    None => {
                        println!("leaf {li}: charts {a},{b} not separated");
                        fails += 1;
                    }
                }
            }
        }
        let edges: Vec<(usize, usize)> = leaf["edges"]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| (e[0].as_u64().unwrap() as usize, e[1].as_u64().unwrap() as usize))
            .collect();
        for (i, j) in edges {
            for k in 0..2 {
                let plus = face_poly(&charts[i], &charts[j], k, 1)[k].clone();
                let minus = face_poly(&charts[i], &charts[j], k, -1)[k].clone();
                // orientation from the value at the face centre (constant coefficient)
                let sg = if plus.c[0] > qi(0) { 1 } else { -1 };
                let mut ok = true;
                for (sigma, h) in [(1i64, plus), (-1, minus)] {
                    let g = h.scale(&qi(sg * sigma)).sub(&Poly::constant(3, &qi(1)));
                    let bern = to_bernstein(&g);
                    faces += 1;
                    match prove_pos(&g.deg, bern, 0, maxd) {
                        Some((m, nc)) => {
                            cells += nc;
                            min_face = Some(match min_face { None => m, Some(o) => o.min(m) });
                        }
                        None => {
                            ok = false;
                        }
                    }
                }
                if !ok {
                    println!("leaf {li}: edge {i}->{j} axis {k} NOT proved");
                    fails += 1;
                }
            }
        }
        // diagnostic: loss enclosures
        let enc: Vec<(Q, Q)> = charts.iter().map(loss_enclosure).collect();
        // vertex n-1 (last of the excursion) above all others?
        let last = n - 1;
        let low_max = enc.iter().enumerate().filter(|(i, _)| *i != last).map(|(_, e)| e.1.clone()).max().unwrap();
        let high_min = enc[last].0.clone();
        let sep = high_min > low_max;
        if sep {
            excursion_ok += 1;
        }
        gmax_low = Some(match gmax_low { None => low_max.clone(), Some(o) => o.max(low_max.clone()) });
        gmin_high = Some(match gmin_high { None => high_min.clone(), Some(o) => o.min(high_min.clone()) });
        loss_lines.push(format!(
            "leaf {li:3} n={n}: loss on vertices 0..{} <= {:.6}, on vertex {last} >= {:.6} {}",
            n - 2,
            low_max.to_f64().unwrap(),
            high_min.to_f64().unwrap(),
            if sep { "separated" } else { "NOT separated" }
        ));
    }
    println!(
        "disjointness: {} leaves, minimum separating margin {:.9}",
        leaves.len(),
        min_sep.as_ref().map(|x| x.to_f64().unwrap()).unwrap_or(f64::NAN)
    );
    println!(
        "faces: {faces} polynomial inequalities, {cells} Bernstein cells (max depth {maxd}), minimum final coefficient {:.9}",
        min_face.as_ref().map(|x| x.to_f64().unwrap()).unwrap_or(f64::NAN)
    );
    println!("--- loss diagnostic (exact Bernstein enclosures over whole charts) ---");
    for l in &loss_lines {
        println!("{l}");
    }
    println!(
        "loss: {excursion_ok}/{} leaves separate the last excursion vertex; global max over other vertices {:.6}, global min on last vertex {:.6}",
        leaves.len(),
        gmax_low.as_ref().unwrap().to_f64().unwrap(),
        gmin_high.as_ref().unwrap().to_f64().unwrap()
    );
    // exact uniform readout: theta = 89/200, errors up to 17/200
    let (lo, hi) = (gmax_low.unwrap(), gmin_high.unwrap());
    let (theta, e) = (q("89/200"), q("17/200"));
    if excursion_ok == leaves.len() && &lo + &e < theta && theta < &hi - &e {
        println!("readout: exact check {lo} + 17/200 < 89/200 < {hi} - 17/200 holds on every leaf");
    } else {
        println!("readout: uniform threshold check FAILED");
        fails += 1;
    }
    if fails > 0 {
        println!("FAIL: {fails} checks failed");
        std::process::exit(1);
    }
    println!("PASS: exact tiling, chart structure, disjointness and all covering faces, without dynacert.");
}

#[cfg(test)]
mod tests {
    use super::*;
    fn eval_mono(p: &Poly, x: &[Q]) -> Q {
        let mut s = Q::zero();
        for i in 0..p.c.len() {
            let e = Poly::exps(&p.deg, i);
            let mut t = p.c[i].clone();
            for k in 0..x.len() {
                t *= x[k].pow(e[k] as i32);
            }
            s += t;
        }
        s
    }
    fn eval_bern(deg: &[usize], b: &[Q], u: &[Q]) -> Q {
        let mut s = Q::zero();
        for i in 0..b.len() {
            let e = Poly::exps(deg, i);
            let mut t = b[i].clone();
            for k in 0..u.len() {
                let n = deg[k];
                t *= binom(n, e[k]) * u[k].pow(e[k] as i32) * (qi(1) - &u[k]).pow((n - e[k]) as i32);
            }
            s += t;
        }
        s
    }
    // Bernstein form and both de Casteljau halves reproduce the polynomial exactly.
    #[test]
    fn bernstein_identity_on_real_face() {
        let leaves: Vec<Value> = serde_json::from_slice(&std::fs::read("rectangle.json").unwrap()).unwrap();
        let ch: Vec<Chart> = leaves[0]["charts"].as_array().unwrap().iter().map(Chart::new).collect();
        let p = face_poly(&ch[0], &ch[1], 1, -1)[0].clone();
        let b = to_bernstein(&p);
        let (lo, hi) = casteljau(&p.deg, &b, 1);
        for u in [["1/3", "2/7", "5/9"], ["0", "1", "1/2"], ["3/4", "1/10", "0"]] {
            let u: Vec<Q> = u.iter().map(|s| q(s)).collect();
            let x: Vec<Q> = u.iter().map(|v| qi(2) * v - qi(1)).collect();
            let v = eval_mono(&p, &x);
            assert_eq!(eval_bern(&p.deg, &b, &u), v);
            let mut ul = u.clone();
            ul[1] = &u[1] * qi(2); // point of the lower half in local coords
            if ul[1] <= qi(1) {
                assert_eq!(eval_bern(&p.deg, &lo, &ul), v);
            } else {
                let mut uh = u.clone();
                uh[1] = &u[1] * qi(2) - qi(1);
                assert_eq!(eval_bern(&p.deg, &hi, &uh), v);
            }
        }
    }
    #[test]
    fn negative_value_is_rejected() {
        // x^2 - 1/100 on [-1,1] is negative at 0: must not be proved
        let x = Poly::affine(1, &qi(0), &[qi(1)]);
        let g = x.mul(&x).sub(&Poly::constant(1, &q("1/100")));
        assert!(prove_pos(&g.deg, to_bernstein(&g), 0, 12).is_none());
        let h = x.mul(&x).add(&Poly::constant(1, &q("1/100")));
        assert!(prove_pos(&h.deg, to_bernstein(&h), 0, 12).is_some());
    }
}
