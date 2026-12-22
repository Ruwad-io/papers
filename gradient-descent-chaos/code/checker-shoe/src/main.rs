// Standalone checker for a rank-two horseshoe of gradient descent on two-example quadratic regression.
//
// Model. Unit inputs x1, x2 with <x1,x2> = c, labels y = (1, 3/2), step alpha. In the Gram coordinates
//   s1 = |U x1|^2, s2 = |U x2|^2, b = <U x1, U x2>
// one step of gradient descent acts by the polynomial map R (see `map`).
//
// Witness. A list of h-sets N_i = { x : |B_i (x - x_i)|_inf <= 1 } (first coordinate = exit direction,
// the two others = entry directions) and a list of edges i -> j.
//
// Claim checked by `verify`, for every (alpha, c) of the parameter box of the witness:
//  (E) for every edge i -> j, with y = B_j (R(x) - x_j):
//        every x of N_i has |y2| < 1 and |y3| < 1;
//        the two faces {z1 = -1}, {z1 = +1} of N_i go to {y1 < -1} and {y1 > 1}, one each.
//      Then the straight-line homotopy to (z1, z2, z3) -> (+-2 z1, 0, 0) shows that N_i covers N_j in the
//      sense of Gidea and Zgliczynski.
//  (R) every N_i lies in { s1 > 0, s2 > 0, s1 s2 - b^2 > 0, s1 <= 23/16, s2 <= 21/8 }.
//  (D) every marker set is disjoint from every other set of the witness.
//  (G) the graph is: a cycle of `period` sets through set 0, and loops that leave set 0 and come back to
//      set 0, each with one marker.
// All decisions use integer arithmetic: numbers are integers times 2^-40, products are rounded outward.
// The command `build` searches a witness in floating point; it is not part of the proof.
use std::io::Write;

const SH: u32 = 40;
const ONE: i128 = 1i128 << SH;

#[derive(Clone, Copy, Debug)]
struct Iv {
    lo: i128,
    hi: i128,
}
fn fl(x: i128) -> i128 {
    x >> SH
}
fn ce(x: i128) -> i128 {
    -((-x) >> SH)
}
impl Iv {
    fn new(lo: i128, hi: i128) -> Iv {
        assert!(lo <= hi);
        Iv { lo, hi }
    }
    fn pt(x: i128) -> Iv {
        Iv { lo: x, hi: x }
    }
    fn int(n: i64) -> Iv {
        Iv::pt(n as i128 * ONE)
    }
    fn add(self, o: Iv) -> Iv {
        Iv { lo: self.lo + o.lo, hi: self.hi + o.hi }
    }
    fn sub(self, o: Iv) -> Iv {
        Iv { lo: self.lo - o.hi, hi: self.hi - o.lo }
    }
    fn neg(self) -> Iv {
        Iv { lo: -self.hi, hi: -self.lo }
    }
    fn mul(self, o: Iv) -> Iv {
        let p = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        Iv { lo: fl(*p.iter().min().unwrap()), hi: ce(*p.iter().max().unwrap()) }
    }
    fn sqr(self) -> Iv {
        let (a, b) = (self.lo * self.lo, self.hi * self.hi);
        if self.lo >= 0 || self.hi <= 0 {
            Iv { lo: fl(a.min(b)), hi: ce(a.max(b)) }
        } else {
            Iv { lo: 0, hi: ce(a.max(b)) }
        }
    }
    fn twice(self) -> Iv {
        Iv { lo: 2 * self.lo, hi: 2 * self.hi }
    }
    fn mag(self) -> i128 {
        self.lo.abs().max(self.hi.abs())
    }
}

#[derive(Clone, Copy)]
struct Par {
    a: Iv,
    c: Iv,
}

// natural interval extension of R
fn map(x: [Iv; 3], par: Par) -> [Iv; 3] {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let e1 = s1.sub(Iv::int(1));
    let e2 = s2.sub(Iv::pt(3 * ONE / 2));
    let ac = par.a.mul(par.c);
    let p = Iv::int(1).sub(par.a.mul(e1));
    let q = ac.mul(e2).neg();
    let r = ac.mul(e1).neg();
    let t = Iv::int(1).sub(par.a.mul(e2));
    [
        p.sqr().mul(s1).add(p.mul(q).mul(b).twice()).add(q.sqr().mul(s2)),
        r.sqr().mul(s1).add(r.mul(t).mul(b).twice()).add(t.sqr().mul(s2)),
        p.mul(r).mul(s1).add(p.mul(t).add(q.mul(r)).mul(b)).add(q.mul(t).mul(s2)),
    ]
}
// interval Jacobian of R with respect to (s1, s2, b)
fn jac(x: [Iv; 3], par: Par) -> [[Iv; 3]; 3] {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let e1 = s1.sub(Iv::int(1));
    let e2 = s2.sub(Iv::pt(3 * ONE / 2));
    let a = par.a;
    let ac = par.a.mul(par.c);
    let p = Iv::int(1).sub(a.mul(e1));
    let q = ac.mul(e2).neg();
    let r = ac.mul(e1).neg();
    let t = Iv::int(1).sub(a.mul(e2));
    let ps1qb = p.mul(s1).add(q.mul(b));
    let pbqs2 = p.mul(b).add(q.mul(s2));
    let rs1tb = r.mul(s1).add(t.mul(b));
    let rbts2 = r.mul(b).add(t.mul(s2));
    [
        [p.sqr().sub(a.mul(ps1qb).twice()), q.sqr().sub(ac.mul(pbqs2).twice()), p.mul(q).twice()],
        [r.sqr().sub(ac.mul(rs1tb).twice()), t.sqr().sub(a.mul(rbts2).twice()), r.mul(t).twice()],
        [
            p.mul(r).sub(a.mul(rs1tb)).sub(ac.mul(ps1qb)),
            q.mul(t).sub(a.mul(pbqs2)).sub(ac.mul(rbts2)),
            p.mul(t).add(q.mul(r)),
        ],
    ]
}

// ---------------------------------------------------------------- witness

#[derive(Clone)]
struct HSet {
    x: [i128; 3],      // centre
    b: [[i128; 3]; 3], // chart: z = B (x - centre); this DEFINES the set
    a: [[i128; 3]; 3], // approximate inverse of B (a hint; its quality is checked)
}
struct Witness {
    alo: i128,
    ahi: i128,
    clo: i128,
    chi: i128,
    period: usize,
    sets: Vec<HSet>,
    edges: Vec<(usize, usize)>,
    markers: Vec<usize>,
}

fn write_witness(w: &Witness, path: &str) {
    let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
    writeln!(f, "gd-shoe-witness 1").unwrap();
    writeln!(f, "scale 2^-{}", SH).unwrap();
    writeln!(f, "params {} {} {} {}", w.alo, w.ahi, w.clo, w.chi).unwrap();
    writeln!(f, "period {}", w.period).unwrap();
    writeln!(f, "sets {}", w.sets.len()).unwrap();
    for s in &w.sets {
        let mut v: Vec<String> = s.x.iter().map(|t| t.to_string()).collect();
        for m in [&s.b, &s.a] {
            for r in m.iter() {
                for t in r.iter() {
                    v.push(t.to_string());
                }
            }
        }
        writeln!(f, "{}", v.join(" ")).unwrap();
    }
    writeln!(f, "edges {}", w.edges.len()).unwrap();
    for (i, j) in &w.edges {
        writeln!(f, "{} {}", i, j).unwrap();
    }
    writeln!(f, "markers {}", w.markers.len()).unwrap();
    for m in &w.markers {
        writeln!(f, "{}", m).unwrap();
    }
}
fn read_witness(path: &str) -> Witness {
    let txt = std::fs::read_to_string(path).expect("cannot read witness");
    let mut it = txt.lines();
    assert_eq!(it.next().unwrap().trim(), "gd-shoe-witness 1");
    assert_eq!(it.next().unwrap().trim(), format!("scale 2^-{}", SH));
    let nums = |l: &str, key: &str| -> Vec<i128> {
        let mut t = l.split_whitespace();
        assert_eq!(t.next().unwrap(), key);
        t.map(|s| s.parse().unwrap()).collect()
    };
    let p = nums(it.next().unwrap(), "params");
    assert_eq!(p.len(), 4);
    let period = nums(it.next().unwrap(), "period")[0] as usize;
    let n = nums(it.next().unwrap(), "sets")[0] as usize;
    let mut sets = Vec::new();
    for _ in 0..n {
        let v: Vec<i128> = it.next().unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        assert_eq!(v.len(), 21);
        let mut s = HSet { x: [v[0], v[1], v[2]], b: [[0; 3]; 3], a: [[0; 3]; 3] };
        for i in 0..3 {
            for j in 0..3 {
                s.b[i][j] = v[3 + 3 * i + j];
                s.a[i][j] = v[12 + 3 * i + j];
            }
        }
        sets.push(s);
    }
    let ne = nums(it.next().unwrap(), "edges")[0] as usize;
    let mut edges = Vec::new();
    for _ in 0..ne {
        let v: Vec<usize> = it.next().unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        assert!(v.len() == 2 && v[0] < n && v[1] < n);
        edges.push((v[0], v[1]));
    }
    let nm = nums(it.next().unwrap(), "markers")[0] as usize;
    let mut markers = Vec::new();
    for _ in 0..nm {
        let m: usize = it.next().unwrap().trim().parse().unwrap();
        assert!(m < n);
        markers.push(m);
    }
    Witness { alo: p[0], ahi: p[1], clo: p[2], chi: p[3], period, sets, edges, markers }
}

// ---------------------------------------------------------------- verification

// eta such that N = { x : |B(x-x0)| <= 1 } is contained in { x0 + A z : |z|_inf <= 1 + eta }.
// With E = B A and |E - I|_inf <= eps < 1/2 (row sums), B is invertible, B^-1 = A E^-1, and for
// |z| <= 1, |E^-1 z - z| <= eps/(1-eps) <= 2 eps.
fn eta(s: &HSet) -> Option<i128> {
    let mut eps = 0i128;
    for i in 0..3 {
        let mut row = 0i128;
        for j in 0..3 {
            let mut e = Iv::pt(0);
            for k in 0..3 {
                e = e.add(Iv::pt(s.b[i][k]).mul(Iv::pt(s.a[k][j])));
            }
            if i == j {
                e = e.sub(Iv::int(1));
            }
            row += e.mag();
        }
        eps = eps.max(row);
    }
    if eps >= ONE / 4 {
        None
    } else {
        Some(2 * eps + 1)
    }
}
// box of x for z in the cell zc (already inflated)
fn xbox(s: &HSet, zc: [Iv; 3]) -> [Iv; 3] {
    let mut x = [Iv::pt(0); 3];
    for i in 0..3 {
        let mut v = Iv::pt(s.x[i]);
        for k in 0..3 {
            v = v.add(Iv::pt(s.a[i][k]).mul(zc[k]));
        }
        x[i] = v;
    }
    x
}
// enclosure of y = B_m (R(x) - x_m) over x = x_n + A_n z, z in zc: mean value form in z
fn image(n: &HSet, m: &HSet, zc: [Iv; 3], par: Par) -> [Iv; 3] {
    let zm = [(zc[0].lo + zc[0].hi) >> 1, (zc[1].lo + zc[1].hi) >> 1, (zc[2].lo + zc[2].hi) >> 1];
    let xm = xbox(n, [Iv::pt(zm[0]), Iv::pt(zm[1]), Iv::pt(zm[2])]);
    let fm = map(xm, par);
    let j = jac(xbox(n, zc), par);
    // G = B_m J A_n
    let mut ja = [[Iv::pt(0); 3]; 3];
    for i in 0..3 {
        for k in 0..3 {
            let mut v = Iv::pt(0);
            for l in 0..3 {
                v = v.add(j[i][l].mul(Iv::pt(n.a[l][k])));
            }
            ja[i][k] = v;
        }
    }
    let mut y = [Iv::pt(0); 3];
    for i in 0..3 {
        let mut v = Iv::pt(0);
        for l in 0..3 {
            v = v.add(Iv::pt(m.b[i][l]).mul(fm[l].sub(Iv::pt(m.x[l]))));
        }
        for k in 0..3 {
            let mut g = Iv::pt(0);
            for l in 0..3 {
                g = g.add(Iv::pt(m.b[i][l]).mul(ja[l][k]));
            }
            v = v.add(g.mul(Iv::new(zc[k].lo - zm[k], zc[k].hi - zm[k])));
        }
        y[i] = v;
    }
    y
}
fn split(zc: [Iv; 3]) -> [[Iv; 3]; 2] {
    let mut k = 0;
    for i in 1..3 {
        if zc[i].hi - zc[i].lo > zc[k].hi - zc[k].lo {
            k = i;
        }
    }
    let mid = (zc[k].lo + zc[k].hi) >> 1;
    let (mut l, mut r) = (zc, zc);
    l[k] = Iv::new(zc[k].lo, mid);
    r[k] = Iv::new(mid, zc[k].hi);
    [l, r]
}
// condition (E), first part, on a cell; `cells` counts the leaves used
fn cover_cell(n: &HSet, m: &HSet, zc: [Iv; 3], par: Par, depth: u32, cells: &mut u64) -> bool {
    let y = image(n, m, zc, par);
    if y[1].mag() < ONE && y[2].mag() < ONE {
        *cells += 1;
        return true;
    }
    // give up (answer "not verified") beyond BUDGET pieces: a failure is never a proof of anything
    if depth == 0 || *cells > BUDGET {
        return false;
    }
    let h = split(zc);
    cover_cell(n, m, h[0], par, depth - 1, cells) && cover_cell(n, m, h[1], par, depth - 1, cells)
}
// sign of y1 on a face cell: -1 if y1 < -1 everywhere, +1 if y1 > 1 everywhere, 0 if undecided
fn face_cell(n: &HSet, m: &HSet, zc: [Iv; 3], par: Par, depth: u32) -> i32 {
    let y = image(n, m, zc, par);
    if y[0].hi < -ONE {
        return -1;
    }
    if y[0].lo > ONE {
        return 1;
    }
    if depth == 0 || depth + 12 < DEPTH {
        return 0;
    }
    let h = split(zc);
    let a = face_cell(n, m, h[0], par, depth - 1);
    if a == 0 {
        return 0;
    }
    if face_cell(n, m, h[1], par, depth - 1) == a {
        a
    } else {
        0
    }
}
const DEPTH: u32 = 24;
const BUDGET: u64 = 4096;
fn check_edge(n: &HSet, m: &HSet, par: Par) -> Result<(i32, u64), String> {
    let e = eta(n).ok_or("bad inverse hint")?;
    eta(m).ok_or("bad inverse hint")?;
    let full = Iv::new(-ONE - e, ONE + e);
    let mut cells = 0u64;
    if !cover_cell(n, m, [full, full, full], par, DEPTH, &mut cells) {
        return Err("image leaves the entry strip".into());
    }
    let l = face_cell(n, m, [Iv::new(-ONE - e, -ONE + e), full, full], par, DEPTH);
    let r = face_cell(n, m, [Iv::new(ONE - e, ONE + e), full, full], par, DEPTH);
    if l != 0 && r == -l {
        Ok((r, cells))
    } else {
        Err(format!("faces not on opposite sides ({}, {})", l, r))
    }
}
// condition (R) on a cell
fn region_cell(s: &HSet, zc: [Iv; 3], depth: u32) -> bool {
    let x = xbox(s, zc);
    let det = x[0].mul(x[1]).sub(x[2].sqr());
    if x[0].lo > 0 && x[1].lo > 0 && det.lo > 0 && x[0].hi <= 23 * ONE / 16 && x[1].hi <= 21 * ONE / 8 {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let h = split(zc);
    region_cell(s, h[0], depth - 1) && region_cell(s, h[1], depth - 1)
}
// N and M disjoint: every x of N has |B_m (x - x_m)|_inf > 1
fn disjoint_cell(n: &HSet, m: &HSet, zc: [Iv; 3], depth: u32) -> bool {
    let x = xbox(n, zc);
    for i in 0..3 {
        let mut v = Iv::pt(0);
        for l in 0..3 {
            v = v.add(Iv::pt(m.b[i][l]).mul(x[l].sub(Iv::pt(m.x[l]))));
        }
        if v.lo > ONE || v.hi < -ONE {
            return true;
        }
    }
    if depth == 0 {
        return false;
    }
    let h = split(zc);
    disjoint_cell(n, m, h[0], depth - 1) && disjoint_cell(n, m, h[1], depth - 1)
}

macro_rules! out {
    ($q:expr, $($t:tt)*) => { if !$q { println!($($t)*); } };
}
fn verify(path: &str) -> bool {
    verify_full(path, false).0
}
// returns (pass, loop lengths, X scaled by 2^40)
fn verify_full(path: &str, quiet: bool) -> (bool, Vec<usize>, i128) {
    let mut xbest = 0i128;
    let w = read_witness(path);
    let par = Par { a: Iv::new(w.alo, w.ahi), c: Iv::new(w.clo, w.chi) };
    let sc = ONE as f64;
    out!(quiet, "witness {}", path);
    out!(quiet, 
        "parameter box: alpha in [{}, {}] / 2^{SH}, c in [{}, {}] / 2^{SH}  (about [{:.9}, {:.9}] x [{:.9}, {:.9}])",
        w.alo, w.ahi, w.clo, w.chi,
        w.alo as f64 / sc, w.ahi as f64 / sc, w.clo as f64 / sc, w.chi as f64 / sc
    );
    let n = w.sets.len();
    out!(quiet, "sets: {}, edges: {}, markers: {}", n, w.edges.len(), w.markers.len());
    let mut ok = true;
    // (E)
    let mut bad = 0;
    let mut cells = 0u64;
    for &(i, j) in &w.edges {
        match check_edge(&w.sets[i], &w.sets[j], par) {
            Ok((_, c)) => cells += c,
            Err(e) => {
                bad += 1;
                if bad <= 10 {
                    out!(quiet, "  edge {} -> {} FAILS: {}", i, j, e);
                }
            }
        }
    }
    out!(quiet, "(E) covering relations: {} checked, {} failed, {} cells", w.edges.len(), bad, cells);
    ok &= bad == 0;
    // (R)
    let mut badr = 0;
    for s in &w.sets {
        let good = match eta(s) {
            Some(e) => {
                let full = Iv::new(-ONE - e, ONE + e);
                region_cell(s, [full, full, full], 12)
            }
            None => false,
        };
        if !good {
            badr += 1;
        }
    }
    out!(quiet, "(R) sets inside {{s1>0, s2>0, s1 s2 > b^2, s1 <= 23/16, s2 <= 21/8}}: {} failed", badr);
    ok &= badr == 0;
    // (D)
    let mut badd = 0;
    for &m in &w.markers {
        for i in 0..n {
            if i == m {
                continue;
            }
            let good = match eta(&w.sets[i]) {
                Some(e) => {
                    let full = Iv::new(-ONE - e, ONE + e);
                    disjoint_cell(&w.sets[i], &w.sets[m], [full, full, full], 12)
                }
                None => false,
            };
            if !good {
                badd += 1;
            }
        }
    }
    out!(quiet, "(D) markers disjoint from every other set: {} failed", badd);
    ok &= badd == 0;
    // (G) graph shape
    let mut out: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(i, j) in &w.edges {
        out[i].push(j);
    }
    let mut shape = w.period >= 1 && n >= w.period;
    for i in 0..w.period.min(n) {
        shape &= out[i].contains(&((i + 1) % w.period));
    }
    let mut used = vec![false; n];
    for i in 0..w.period.min(n) {
        used[i] = true;
    }
    let mut loops: Vec<usize> = Vec::new();
    let mut marked = 0;
    if shape {
        for &start in out[0].iter().filter(|&&j| j >= w.period) {
            let mut len = 1;
            let mut v = start;
            let mut has_marker = 0;
            loop {
                if used[v] || out[v].len() != 1 {
                    shape = false;
                    break;
                }
                used[v] = true;
                if w.markers.contains(&v) {
                    has_marker += 1;
                }
                len += 1;
                v = out[v][0];
                if v == 0 {
                    break;
                }
            }
            shape &= has_marker == 1;
            marked += has_marker;
            loops.push(len);
        }
        for i in 1..w.period {
            shape &= out[i].len() == 1;
        }
        // set 0 has exactly one edge into the cycle and one into each loop, and no edge is listed twice
        shape &= out[0].len() == 1 + loops.len() && w.edges.len() == n + loops.len();
        shape &= used.iter().all(|&u| u) && marked == w.markers.len() && !loops.is_empty();
    }
    out!(quiet, "(G) cycle of length {} through set 0, loops through set 0 of lengths {:?}: {}", w.period, loops, if shape { "ok" } else { "FAILS" });
    ok &= shape;
    if shape {
        // entropy: h >= log x where x^-period + sum_l x^-l = 1 ; find a lower bound of the root by bisection (report only)
        let f = |x: f64| x.powi(-(w.period as i32)) + loops.iter().map(|&l| x.powi(-(l as i32))).sum::<f64>();
        let (mut lo, mut hi) = (1.0f64, 2.0f64);
        for _ in 0..200 {
            let mid = 0.5 * (lo + hi);
            if f(mid) > 1.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        // rigorous: X = fixed-point number just below the root; check sum_l X^-l >= 1 with outward rounding
        let xq = ((lo - 1e-7) * ONE as f64) as i128;
        let pw = |e: usize| -> Iv {
            let mut v = Iv::int(1);
            for _ in 0..e {
                v = v.mul(Iv::pt(xq));
            }
            v
        };
        // sum_l X^-l >= 1  <=>  sum_l X^(L-l) >= X^L with L the largest length
        let big = *loops.iter().max().unwrap().max(&w.period);
        let mut lhs = pw(big - w.period).lo;
        for &l in &loops {
            lhs += pw(big - l).lo;
        }
        let good = lhs >= pw(big).hi;
        out!(quiet, "    entropy: X = {} / 2^{SH} (about {:.9}) satisfies X^-{} + sum X^-l >= 1: {}; log X is about {:.6}", xq, xq as f64 / ONE as f64, w.period, good, (xq as f64 / ONE as f64).ln());
        ok &= good;
        xbest = xq;
    }
    out!(quiet, "{}", if ok { "PASS" } else { "FAIL" });
    (ok, loops, xbest)
}


// ---------------------------------------------------------------- families of witnesses over an interval of alpha
// Upper bound of exp(n/d) for 0 <= n/d <= 1/2, in units of 2^-40: Taylor polynomial of degree 8 with every
// term rounded up, plus twice the next term (the tail is at most the next term times 1/(1 - 1/2)).
fn exp_upper(n: i128, d: i128) -> i128 {
    assert!(n >= 0 && d > 0 && 2 * n <= d);
    let mut term = ONE; // t^k / k!, rounded up
    let mut sum = ONE;
    for k in 1..=9i128 {
        term = -((-(term * n)).div_euclid(d * k));
        sum += if k == 9 { 2 * term } else { term };
    }
    sum
}
fn rat_floor(n: i128, d: i128) -> i128 {
    (n * ONE).div_euclid(d)
}
fn rat_ceil(n: i128, d: i128) -> i128 {
    -((-n * ONE).div_euclid(d))
}
fn parse_rat(s: &str) -> (i128, i128) {
    let mut t = s.split('/');
    let n: i128 = t.next().unwrap().parse().unwrap();
    let d: i128 = t.next().map(|x| x.parse().unwrap()).unwrap_or(1);
    (n, d)
}
// 1099512 >= 10^-6 * 2^40 : the c-box [floor(2^40/3) - CH, ceil(2^40/3) + CH] contains [1/3 - 1e-6, 1/3 + 1e-6]
const CH: i128 = 1099512;

// search (not part of the proof): tile [alo, ahi] and build one witness per tile, splitting on failure
fn chain(dir: &str, alo: i128, ahi: i128, width: i128) {
    std::fs::create_dir_all(dir).unwrap();
    let configs: [(f64, usize); 8] = [(1e-3, 0), (2e-3, 0), (5e-4, 0), (1.5e-3, 0), (1e-3, 1), (2e-3, 1), (5e-4, 1), (2e-4, 0)];
    let mut stack: Vec<(i128, i128, u32)> = Vec::new();
    let mut x = ahi;
    while x > alo {
        let lo = (x - width).max(alo);
        stack.push((lo, x, 0));
        x = lo;
    }
    let (mut done, mut failed) = (0, 0);
    while let Some((lo, hi, depth)) = stack.pop() {
        let path = format!("{}/a-{}-{}.txt", dir, lo, hi);
        let mut good = false;
        for &(rho, skip) in &configs {
            let args: Vec<String> = [
                path.as_str(), "--alpha-fix", &lo.to_string(), &hi.to_string(), "--c-half", "1e-6",
                "--rho-u", &rho.to_string(), "--rho-s", &rho.to_string(), "--skip", &skip.to_string(), "--quiet",
            ].iter().map(|s| s.to_string()).collect();
            let _ = std::fs::remove_file(&path);
            build::run(&args);
            if std::path::Path::new(&path).exists() && verify_full(&path, true).0 {
                good = true;
                break;
            }
        }
        if good {
            done += 1;
            if done % 50 == 0 {
                eprintln!("{} witnesses, at alpha about {:.6}", done, lo as f64 / ONE as f64);
            }
        } else {
            let _ = std::fs::remove_file(&path);
            if depth < 6 && hi - lo > 1 {
                let mid = (lo + hi) / 2;
                stack.push((mid, hi, depth + 1));
                stack.push((lo, mid, depth + 1));
            } else {
                failed += 1;
                eprintln!("NO WITNESS for [{}, {}] (about {:.9})", lo, hi, lo as f64 / ONE as f64);
            }
        }
    }
    eprintln!("chain: {} witnesses, {} tiles without witness", done, failed);
}

// the proof for an interval: every witness of <dir> passes, their boxes cover [alo, ahi] x [1/3 - 1e-6, 1/3 + 1e-6]
fn verify_all(dir: &str, an: (i128, i128), bn: (i128, i128)) -> bool {
    let (a0, a1) = (rat_floor(an.0, an.1), rat_ceil(bn.0, bn.1));
    let (c0, c1) = (rat_floor(1, 3) - CH, rat_ceil(1, 3) + CH);
    let mut names: Vec<String> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).filter(|n| n.ends_with(".txt")).collect();
    names.sort();
    let mut items: Vec<(i128, i128)> = Vec::new();
    let mut ok = true;
    let mut hist: std::collections::BTreeMap<usize, (usize, i128)> = std::collections::BTreeMap::new();
    let (mut nsets, mut nedges) = (0usize, 0usize);
    for n in &names {
        let path = format!("{}/{}", dir, n);
        let w = read_witness(&path);
        let (pass, loops, x) = verify_full(&path, true);
        if !pass || loops.len() != 1 {
            println!("  {} FAILS", n);
            ok = false;
            continue;
        }
        // statement of the lemma: period five, loop length in the list, X above e^0.0319 (e^0.0417 for
        // length 40), alpha-interval of length at most 4e-5
        let l = loops[0];
        let xmin = if l == 40 { exp_upper(417, 10000) } else { exp_upper(319, 10000) };
        if w.period != 5 || ![40, 45, 50, 55, 60].contains(&l) || x < xmin || w.ahi - w.alo > rat_floor(4, 100000) {
            println!("  {}: not of the stated form", n);
            ok = false;
            continue;
        }
        if w.clo > c0 || w.chi < c1 {
            println!("  {}: c-box too small", n);
            ok = false;
            continue;
        }
        nsets += w.sets.len();
        nedges += w.edges.len();
        let e = hist.entry(loops[0]).or_insert((0, x));
        e.0 += 1;
        e.1 = e.1.min(x);
        items.push((w.alo, w.ahi));
    }
    items.sort();
    let mut cur = a0;
    for &(lo, hi) in &items {
        if lo > cur {
            break;
        }
        cur = cur.max(hi);
    }
    let covered = cur >= a1;
    println!("directory {}: {} witnesses, {} sets, {} covering relations", dir, names.len(), nsets, nedges);
    println!("every witness passes (E), (R), (D), (G), (X), has period 5, loop length in {{40,45,50,55,60}}, alpha-interval of length <= 4e-5 and the c-box [{}, {}] / 2^{}: {}", c0, c1, SH, ok);
    println!("log X > 0.0417 for loop length 40 and log X > 0.0319 in all cases (X >= {} resp. {} >= exp of these numbers) is part of the previous test", exp_upper(417, 10000), exp_upper(319, 10000));
    println!("alpha-boxes cover [{}/{}, {}/{}]: {}", an.0, an.1, bn.0, bn.1, covered);
    for (l, (cnt, x)) in &hist {
        println!("  loop length {}: {} witnesses, smallest X = {} / 2^{} (about {:.9}, log X about {:.6})", l, cnt, x, SH, *x as f64 / ONE as f64, (*x as f64 / ONE as f64).ln());
    }
    ok &= covered;
    println!("{}", if ok { "PASS" } else { "FAIL" });
    ok
}

// ---------------------------------------------------------------- floating-point search (not part of the proof)
mod build;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("verify") => {
            let ok = verify(&args[2]);
            std::process::exit(if ok { 0 } else { 1 });
        }
        Some("build") => build::run(&args[2..]),
        Some("chain") => {
            let (a, b) = (parse_rat(&args[3]), parse_rat(&args[4]));
            let width = (args[5].parse::<f64>().unwrap() * ONE as f64) as i128;
            chain(&args[2], rat_floor(a.0, a.1), rat_ceil(b.0, b.1), width);
        }
        Some("verify-all") => {
            let ok = verify_all(&args[2], parse_rat(&args[3]), parse_rat(&args[4]));
            std::process::exit(if ok { 0 } else { 1 });
        }
        _ => {
            eprintln!("usage: verify <witness> | verify-all <dir> <alpha-lo> <alpha-hi> | build <out> [options] | chain <dir> <alpha-lo> <alpha-hi> <tile width>");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn archived_witnesses_pass_and_corrupted_ones_fail() {
        for name in ["witnesses/alpha-095.txt", "witnesses/alpha-096.txt"] {
            assert!(verify(name));
            // move the centre of one set of the loop by 2^-12 along s1: a covering relation must fail
            let mut w = read_witness(name);
            w.sets[20].x[0] += ONE >> 12;
            let tmp = std::env::temp_dir().join("gd-shoe-corrupted.txt");
            write_witness(&w, tmp.to_str().unwrap());
            assert!(!verify(tmp.to_str().unwrap()));
            // drop the marker: the graph test must fail
            let mut w = read_witness(name);
            w.markers.clear();
            write_witness(&w, tmp.to_str().unwrap());
            assert!(!verify(tmp.to_str().unwrap()));
        }
    }
    // the chain of witnesses for 19/20 <= alpha <= 24/25: passes; fails with one file removed, with one
    // alpha-interval shortened, and with one centre moved by 2^-10
    #[test]
    fn interval_chain_passes_and_damaged_chains_fail() {
        assert!(verify_all("witnesses-interval", (19, 20), (24, 25)));
        let mut names: Vec<String> = std::fs::read_dir("witnesses-interval").unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        names.sort();
        for case in 0..3 {
            let dir = std::env::temp_dir().join(format!("gd-shoe-chain-{}-{}", std::process::id(), case));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            for (i, n) in names.iter().enumerate() {
                let src = format!("witnesses-interval/{}", n);
                let dst = dir.join(n);
                if i != 300 {
                    std::fs::copy(&src, &dst).unwrap();
                    continue;
                }
                let mut w = read_witness(&src);
                match case {
                    0 => continue,
                    1 => w.ahi = w.alo + 10,
                    _ => w.sets[20].x[0] += ONE >> 10,
                }
                write_witness(&w, dst.to_str().unwrap());
            }
            assert!(!verify_all(dir.to_str().unwrap(), (19, 20), (24, 25)));
            let _ = std::fs::remove_dir_all(&dir);
        }
    }
    #[test]
    fn exp_bound_is_an_upper_bound() {
        for &(n, d) in &[(319i128, 10000i128), (417, 10000), (1, 2), (0, 1)] {
            let e = exp_upper(n, d) as f64 / ONE as f64;
            let t = (n as f64 / d as f64).exp();
            assert!(e >= t && e - t < 1e-7);
        }
    }
    // set 0 must have exactly two outgoing pairs: a pair listed twice is rejected by the graph test
    #[test]
    fn extra_edge_from_set_zero_is_rejected() {
        let mut w = read_witness("witnesses/alpha-095.txt");
        w.edges.push((0, 1)); // listed twice: every covering relation still holds, only the graph test can fail
        let tmp = std::env::temp_dir().join(format!("gd-shoe-extra-edge-{}.txt", std::process::id()));
        write_witness(&w, tmp.to_str().unwrap());
        assert!(!verify(tmp.to_str().unwrap()));
    }
    fn q(n: i128, d: i128) -> i128 {
        n * ONE / d
    }
    // floating-point evaluation of R at three points, compared with the interval map (tolerance 1e-9)
    #[test]
    fn enclosure_contains_point_values() {
        let par = Par { a: Iv::pt(q(19, 20)), c: Iv::pt(q(1, 3)) };
        let par_f = (q(19, 20) as f64 / ONE as f64, q(1, 3) as f64 / ONE as f64);
        for &(a, b, c) in &[(0.73f64, 1.3f64, -0.2f64), (1.1, 0.3, 0.1), (0.9, 2.2, -0.15)] {
            let x = [Iv::pt((a * ONE as f64) as i128), Iv::pt((b * ONE as f64) as i128), Iv::pt((c * ONE as f64) as i128)];
            let y = map(x, par);
            let xf = [x[0].lo as f64 / ONE as f64, x[1].lo as f64 / ONE as f64, x[2].lo as f64 / ONE as f64];
            let yf = build::rmap(xf, par_f.0, par_f.1);
            for i in 0..3 {
                assert!((y[i].lo as f64 / ONE as f64) <= yf[i] + 1e-9 && yf[i] - 1e-9 <= y[i].hi as f64 / ONE as f64);
                assert!(y[i].hi - y[i].lo < 1 << 12);
            }
        }
    }
    #[test]
    fn jacobian_matches_differences() {
        let par = Par { a: Iv::pt(q(19, 20)), c: Iv::pt(q(1, 3)) };
        let x0 = [q(73, 100), q(13, 10), -q(1, 5)];
        let j = jac([Iv::pt(x0[0]), Iv::pt(x0[1]), Iv::pt(x0[2])], par);
        let h = 1i128 << 20; // 2^-20
        for k in 0..3 {
            let mut xp = x0;
            let mut xm = x0;
            xp[k] += h;
            xm[k] -= h;
            let yp = map([Iv::pt(xp[0]), Iv::pt(xp[1]), Iv::pt(xp[2])], par);
            let ym = map([Iv::pt(xm[0]), Iv::pt(xm[1]), Iv::pt(xm[2])], par);
            for i in 0..3 {
                let d = (yp[i].lo - ym[i].lo) as f64 / (2.0 * h as f64);
                let jj = j[i][k].lo as f64 / ONE as f64;
                assert!((d - jj).abs() < 1e-5, "{} {} {} {}", i, k, d, jj);
            }
        }
    }
}
