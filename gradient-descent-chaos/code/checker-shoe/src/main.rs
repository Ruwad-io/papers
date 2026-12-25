// Standalone checker for a rank-two horseshoe of gradient descent on two-example quadratic regression.
//
// Model. Unit inputs x1, x2 with <x1,x2> = c, labels y = (1, 3/2), step alpha. In the Gram coordinates
//   s1 = |U x1|^2, s2 = |U x2|^2, b = <U x1, U x2>
// one step of gradient descent acts by the polynomial map R (see `map`).
//
// Witness. A list of h-sets and a list of edges i -> j, for a box of parameters (alpha, c). At the parameters
// (alpha, c) the set number i is
//     N_i = { x : |B_i (x - x_i - va_i (alpha - alpha0) - vc_i (c - c0))|_inf <= 1 }
// (first coordinate = exit direction, the two others = entry directions; (alpha0, c0) is the midpoint of the
// box, rounded down). Each set also carries a quadratic form Q_i(y) = y1^2 - (g0 y2^2 + 2 g1 y2 y3 + g2 y3^2)
// in its chart coordinates y. The relations are for the map F = R^steps.
//
// Claim checked by `verify`, for every (alpha, c) of the parameter box of the witness:
//  (E) for every edge i -> j, with y = B_j (F(x) - centre of N_j):
//        every x of N_i has |y2| < 1 and |y3| < 1;
//        the two faces {z1 = -1}, {z1 = +1} of N_i go to {y1 < -1} and {y1 > 1}, one each.
//      Then the straight-line homotopy to (z1, z2, z3) -> (+-2 z1, 0, 0) shows that N_i covers N_j in the
//      sense of Gidea and Zgliczynski.
//  (C) for every edge i -> j: g0 > 0, g0 g2 > g1^2 for both forms, and D^T Q_j D - Q_i is positive definite
//      for every matrix D in the entrywise hull of the derivatives of F, in the charts, over the whole of N_i
//      (the cone condition of Kokubu, Wilczak and Zgliczynski in the form of Zgliczynski 2009, Lemma 8).
//  (R) every N_i lies in { s1 > 0, s2 > 0, s1 s2 - b^2 > 0, s1 <= 23/16, s2 <= 21/8 }.
//  (D) every marker set is disjoint from every other set of the witness.
//  (G) the graph is: a cycle of `period` sets through set 0, and loops that leave set 0 and come back to
//      set 0, each with one marker.
//  (X) a number X with X^-(period steps) + sum over loops of X^-(length steps) >= 1.
// `verify-grid` checks all witnesses of a directory and that their parameter boxes tile a rectangle.
// All decisions use integer arithmetic: numbers are integers times 2^-40, products are rounded outward.
// (Floating point appears in two places that cannot make a false statement pass: the reported value of log X,
// and a positive diagonal scaling inside `posdef`, where any positive numbers are allowed.)
// The commands `build` and `grid` search witnesses in floating point; they are not part of the proof.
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
    da: Iv, // alpha - alpha0, where alpha0 is the reference value of the witness
    dc: Iv, // c - c0
    steps: usize, // the relations are for the map R^steps
}
// parameter box [alo, ahi] x [clo, chi]; the reference point is its midpoint rounded down
fn par_box(alo: i128, ahi: i128, clo: i128, chi: i128) -> Par {
    let (a0, c0) = ((alo + ahi) >> 1, (clo + chi) >> 1);
    Par { a: Iv::new(alo, ahi), c: Iv::new(clo, chi), da: Iv::new(alo - a0, ahi - a0), dc: Iv::new(clo - c0, chi - c0), steps: 1 }
}
// the reference point alone
fn par_ref(par: Par) -> Par {
    Par { a: Iv::pt(par.a.lo - par.da.lo), c: Iv::pt(par.c.lo - par.dc.lo), da: Iv::pt(0), dc: Iv::pt(0), steps: par.steps }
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

// interval enclosures of dR/dalpha and dR/dc
fn dpar(x: [Iv; 3], par: Par) -> ([Iv; 3], [Iv; 3]) {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let e1 = s1.sub(Iv::int(1));
    let e2 = s2.sub(Iv::pt(3 * ONE / 2));
    let a = par.a;
    let c = par.c;
    let ac = a.mul(c);
    let p = Iv::int(1).sub(a.mul(e1));
    let q = ac.mul(e2).neg();
    let r = ac.mul(e1).neg();
    let t = Iv::int(1).sub(a.mul(e2));
    let ps1qb = p.mul(s1).add(q.mul(b));
    let pbqs2 = p.mul(b).add(q.mul(s2));
    let rs1tb = r.mul(s1).add(t.mul(b));
    let rbts2 = r.mul(b).add(t.mul(s2));
    // dp/da = -e1, dq/da = -c e2, dr/da = -c e1, dt/da = -e2 ; dq/dc = -a e2, dr/dc = -a e1
    let (ce1, ce2, ae1, ae2) = (c.mul(e1), c.mul(e2), a.mul(e1), a.mul(e2));
    (
        [
            ps1qb.mul(e1).add(pbqs2.mul(ce2)).twice().neg(),
            rs1tb.mul(ce1).add(rbts2.mul(e2)).twice().neg(),
            rs1tb.mul(e1).add(rbts2.mul(ce2)).add(ps1qb.mul(ce1)).add(pbqs2.mul(e2)).neg(),
        ],
        [pbqs2.mul(ae2).twice().neg(), rs1tb.mul(ae1).twice().neg(), rbts2.mul(ae2).add(ps1qb.mul(ae1)).neg()],
    )
}

// ---------------------------------------------------------------- witness

#[derive(Clone)]
struct HSet {
    x: [i128; 3],      // centre at the reference parameters
    va: [i128; 3],     // the centre moves with the parameters: x + va (alpha - alpha0) + vc (c - c0)
    vc: [i128; 3],
    g: [i128; 3],      // cone form in chart coordinates: Q(y) = y1^2 - (g0 y2^2 + 2 g1 y2 y3 + g2 y3^2)
    b: [[i128; 3]; 3], // chart: z = B (x - centre); this DEFINES the set
    a: [[i128; 3]; 3], // approximate inverse of B (a hint; its quality is checked)
}
struct Witness {
    alo: i128,
    ahi: i128,
    clo: i128,
    chi: i128,
    period: usize,
    steps: usize, // the relations are for R^steps
    sets: Vec<HSet>,
    edges: Vec<(usize, usize)>,
    markers: Vec<usize>,
}

fn write_witness(w: &Witness, path: &str) {
    let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
    writeln!(f, "gd-shoe-witness 3").unwrap();
    writeln!(f, "scale 2^-{}", SH).unwrap();
    writeln!(f, "params {} {} {} {}", w.alo, w.ahi, w.clo, w.chi).unwrap();
    writeln!(f, "period {}", w.period).unwrap();
    writeln!(f, "steps {}", w.steps).unwrap();
    writeln!(f, "sets {}", w.sets.len()).unwrap();
    for s in &w.sets {
        let mut v: Vec<String> = s.x.iter().map(|t| t.to_string()).collect();
        v.extend(s.va.iter().chain(s.vc.iter()).map(|t| t.to_string()));
        for m in [&s.b, &s.a] {
            for r in m.iter() {
                for t in r.iter() {
                    v.push(t.to_string());
                }
            }
        }
        v.extend(s.g.iter().map(|t| t.to_string()));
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
    assert_eq!(it.next().unwrap().trim(), "gd-shoe-witness 3");
    assert_eq!(it.next().unwrap().trim(), format!("scale 2^-{}", SH));
    let nums = |l: &str, key: &str| -> Vec<i128> {
        let mut t = l.split_whitespace();
        assert_eq!(t.next().unwrap(), key);
        t.map(|s| s.parse().unwrap()).collect()
    };
    let p = nums(it.next().unwrap(), "params");
    assert_eq!(p.len(), 4);
    let period = nums(it.next().unwrap(), "period")[0] as usize;
    let steps = nums(it.next().unwrap(), "steps")[0] as usize;
    assert!(steps >= 1 && steps <= 16);
    let n = nums(it.next().unwrap(), "sets")[0] as usize;
    let mut sets = Vec::new();
    for _ in 0..n {
        let v: Vec<i128> = it.next().unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        assert_eq!(v.len(), 30);
        let mut s = HSet { x: [v[0], v[1], v[2]], va: [v[3], v[4], v[5]], vc: [v[6], v[7], v[8]], g: [v[27], v[28], v[29]], b: [[0; 3]; 3], a: [[0; 3]; 3] };
        for i in 0..3 {
            for j in 0..3 {
                s.b[i][j] = v[9 + 3 * i + j];
                s.a[i][j] = v[18 + 3 * i + j];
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
    Witness { alo: p[0], ahi: p[1], clo: p[2], chi: p[3], period, steps, sets, edges, markers }
}

// ---------------------------------------------------------------- verification

// The set of a witness at the parameters (alpha, c) is N = { x : |B(x - x0)| <= 1 } with
// x0 = x + va (alpha - alpha0) + vc (c - c0).
// eta such that N is contained in { x0 + A z : |z|_inf <= 1 + eta }.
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
fn xbox(s: &HSet, zc: [Iv; 3], par: Par) -> [Iv; 3] {
    let mut x = [Iv::pt(0); 3];
    for i in 0..3 {
        let mut v = Iv::pt(s.x[i]).add(Iv::pt(s.va[i]).mul(par.da)).add(Iv::pt(s.vc[i]).mul(par.dc));
        for k in 0..3 {
            v = v.add(Iv::pt(s.a[i][k]).mul(zc[k]));
        }
        x[i] = v;
    }
    x
}
// F(z, alpha, c) = R^steps(x_n(alpha, c) + A_n z) for z in the cell zc and (alpha, c) in the box. Returns
//   fm : enclosure of F at the midpoint of zc and the reference parameters,
//   d  : enclosure of dF/dz over the cell and the box,
//   pa, pc : enclosures of dF/dalpha and dF/dc (total derivatives: the centre x_n moves with the parameters).
// Intermediate images are enclosed by the mean value form in the five variables (z, alpha, c).
struct Flow {
    fm: [Iv; 3],
    d: [[Iv; 3]; 3],
    pa: [Iv; 3],
    pc: [Iv; 3],
}
fn mvec(m: &[[Iv; 3]; 3], v: &[Iv; 3]) -> [Iv; 3] {
    let mut r = [Iv::pt(0); 3];
    for i in 0..3 {
        for k in 0..3 {
            r[i] = r[i].add(m[i][k].mul(v[k]));
        }
    }
    r
}
fn flow(n: &HSet, zc: [Iv; 3], par: Par) -> Flow {
    let zm = [(zc[0].lo + zc[0].hi) >> 1, (zc[1].lo + zc[1].hi) >> 1, (zc[2].lo + zc[2].hi) >> 1];
    let dz = [Iv::new(zc[0].lo - zm[0], zc[0].hi - zm[0]), Iv::new(zc[1].lo - zm[1], zc[1].hi - zm[1]), Iv::new(zc[2].lo - zm[2], zc[2].hi - zm[2])];
    // Base point of the mean value form in the parameters: the reference point of the witness when it lies
    // in the box `par`, else the nearest point of the box (a piece of the parameter box cut by `cone_edge`
    // need not contain the reference point, and the derivatives are enclosed over the piece only).
    let pr = par_ref(par);
    let (ar, cr) = (pr.a.lo.max(par.a.lo).min(par.a.hi), pr.c.lo.max(par.c.lo).min(par.c.hi));
    let p0 = Par { a: Iv::pt(ar), c: Iv::pt(cr), da: Iv::pt(ar - pr.a.lo), dc: Iv::pt(cr - pr.c.lo), steps: par.steps };
    let (ia, ic) = (Iv::new(par.a.lo - ar, par.a.hi - ar), Iv::new(par.c.lo - cr, par.c.hi - cr));
    let mut fm = xbox(n, [Iv::pt(zm[0]), Iv::pt(zm[1]), Iv::pt(zm[2])], p0);
    let mut x = xbox(n, zc, par);
    let mut d = ivm(&n.a);
    let mut pa = [Iv::pt(n.va[0]), Iv::pt(n.va[1]), Iv::pt(n.va[2])];
    let mut pc = [Iv::pt(n.vc[0]), Iv::pt(n.vc[1]), Iv::pt(n.vc[2])];
    for s in 0..par.steps {
        let j = jac(x, par);
        let (ra, rc) = dpar(x, par);
        d = mmul(&j, &d);
        let (ja, jc) = (mvec(&j, &pa), mvec(&j, &pc));
        for i in 0..3 {
            pa[i] = ja[i].add(ra[i]);
            pc[i] = jc[i].add(rc[i]);
        }
        fm = map(fm, p0);
        if s + 1 < par.steps {
            let dd = mvec(&d, &dz);
            for i in 0..3 {
                x[i] = fm[i].add(dd[i]).add(pa[i].mul(ia)).add(pc[i].mul(ic));
            }
        }
    }
    Flow { fm, d, pa, pc }
}
// enclosure of y = B_m (F(z, alpha, c) - x_m(alpha, c)) over z in zc and (alpha, c) in the box
fn image(n: &HSet, m: &HSet, zc: [Iv; 3], par: Par) -> [Iv; 3] {
    let zm = [(zc[0].lo + zc[0].hi) >> 1, (zc[1].lo + zc[1].hi) >> 1, (zc[2].lo + zc[2].hi) >> 1];
    let f = flow(n, zc, par);
    let mut y = [Iv::pt(0); 3];
    for i in 0..3 {
        let mut v = Iv::pt(0);
        for l in 0..3 {
            v = v.add(Iv::pt(m.b[i][l]).mul(f.fm[l].sub(Iv::pt(m.x[l]))));
        }
        for k in 0..3 {
            let mut g = Iv::pt(0);
            for l in 0..3 {
                g = g.add(Iv::pt(m.b[i][l]).mul(f.d[l][k]));
            }
            v = v.add(g.mul(Iv::new(zc[k].lo - zm[k], zc[k].hi - zm[k])));
        }
        let (mut ga, mut gc) = (Iv::pt(0), Iv::pt(0));
        for l in 0..3 {
            ga = ga.add(Iv::pt(m.b[i][l]).mul(f.pa[l].sub(Iv::pt(m.va[l]))));
            gc = gc.add(Iv::pt(m.b[i][l]).mul(f.pc[l].sub(Iv::pt(m.vc[l]))));
        }
        v = v.add(ga.mul(par.da)).add(gc.mul(par.dc));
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
// ---- cone condition (C) for the relation n => m at every parameter of the box.
// Charts: y = B (x - centre). The map in charts has derivative D = B_m J B_n^-1. With E = B_n A_n (invertible
// when eta() succeeds), D^T Q_m D - Q_n is positive definite iff M^T Q_m M - E^T Q_n E is, where M = B_m J A_n
// (J the derivative of R^steps).
// We enclose M over the WHOLE set N_n (hull over a subdivision: the hull is what the mean value argument needs)
// and test that every symmetric matrix in the resulting interval matrix is positive definite.
fn qform(g: [i128; 3]) -> [[Iv; 3]; 3] {
    let z = Iv::pt(0);
    [[Iv::int(1), z, z], [z, Iv::pt(-g[0]), Iv::pt(-g[1])], [z, Iv::pt(-g[1]), Iv::pt(-g[2])]]
}
fn mmul(a: &[[Iv; 3]; 3], b: &[[Iv; 3]; 3]) -> [[Iv; 3]; 3] {
    let mut c = [[Iv::pt(0); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                c[i][j] = c[i][j].add(a[i][k].mul(b[k][j]));
            }
        }
    }
    c
}
fn mtr(a: &[[Iv; 3]; 3]) -> [[Iv; 3]; 3] {
    let mut c = *a;
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = a[j][i];
        }
    }
    c
}
fn ivm(a: &[[i128; 3]; 3]) -> [[Iv; 3]; 3] {
    let mut c = [[Iv::pt(0); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = Iv::pt(a[i][j]);
        }
    }
    c
}
// hull of M = B_m dF/dz over the cells of a 2^k-subdivision of the cube zc (F = R^steps in the chart of n)
fn chart_derivative_hull(n: &HSet, m: &HSet, zc: [Iv; 3], par: Par, k: u32, acc: &mut Option<[[Iv; 3]; 3]>) {
    if k > 0 {
        let h = split(zc);
        chart_derivative_hull(n, m, h[0], par, k - 1, acc);
        chart_derivative_hull(n, m, h[1], par, k - 1, acc);
        return;
    }
    let mm = mmul(&ivm(&m.b), &flow(n, zc, par).d);
    *acc = Some(match *acc {
        None => mm,
        Some(mut o) => {
            for i in 0..3 {
                for l in 0..3 {
                    o[i][l] = Iv { lo: o[i][l].lo.min(mm[i][l].lo), hi: o[i][l].hi.max(mm[i][l].hi) };
                }
            }
            o
        }
    });
}
// every symmetric matrix S with entries in p is positive definite. We first rescale: S is positive definite iff
// D S D is, for any positive diagonal D (D only needs to be positive: it is taken close to diag(S)^(-1/2)).
// Then: centre minus (largest row sum of radii) I has positive leading minors.
fn posdef(p0: &[[Iv; 3]; 3]) -> bool {
    let mut d = [ONE; 3];
    for i in 0..3 {
        let mid = ((p0[i][i].lo + p0[i][i].hi) >> 1) as f64 / ONE as f64;
        if !(mid > 0.0) {
            return false;
        }
        d[i] = ((ONE as f64 / mid.sqrt()) as i128).max(1);
    }
    let mut p = *p0;
    for i in 0..3 {
        for j in 0..3 {
            p[i][j] = Iv::pt(d[i]).mul(p0[i][j]).mul(Iv::pt(d[j]));
        }
    }
    let mut c = [[Iv::pt(0); 3]; 3];
    let mut r = 0i128;
    for i in 0..3 {
        let mut row = 0i128;
        for j in 0..3 {
            // entries (i,j) and (j,i) of a symmetric matrix lie in both intervals
            let lo = p[i][j].lo.max(p[j][i].lo);
            let hi = p[i][j].hi.min(p[j][i].hi);
            if lo > hi {
                return false;
            }
            let mid = (lo + hi) >> 1;
            c[i][j] = Iv::pt(mid);
            row += (hi - mid).max(mid - lo);
        }
        r = r.max(row);
    }
    for i in 0..3 {
        c[i][i] = c[i][i].sub(Iv::pt(r + 1));
    }
    let m1 = c[0][0];
    let m2 = c[0][0].mul(c[1][1]).sub(c[0][1].mul(c[1][0]));
    let m3 = c[0][0].mul(c[1][1].mul(c[2][2]).sub(c[1][2].mul(c[2][1])))
        .sub(c[0][1].mul(c[1][0].mul(c[2][2]).sub(c[1][2].mul(c[2][0]))))
        .add(c[0][2].mul(c[1][0].mul(c[2][1]).sub(c[1][1].mul(c[2][0]))));
    m1.lo > 0 && m2.lo > 0 && m3.lo > 0
}
fn cone_edge_box(n: &HSet, m: &HSet, par: Par, e: i128) -> bool {
    let full = Iv::new(-ONE - e, ONE + e);
    let ee = mmul(&ivm(&n.b), &ivm(&n.a));
    let rhs = mmul(&mtr(&ee), &mmul(&qform(n.g), &ee));
    for k in [0u32, 3, 6] {
        let mut acc = None;
        chart_derivative_hull(n, m, [full, full, full], par, k, &mut acc);
        let mm = acc.unwrap();
        let lhs = mmul(&mtr(&mm), &mmul(&qform(m.g), &mm));
        let mut p = lhs;
        for i in 0..3 {
            for j in 0..3 {
                p[i][j] = lhs[i][j].sub(rhs[i][j]);
            }
        }
        if posdef(&p) {
            return true;
        }
    }
    false
}
// the parameter box may be cut in pieces: the condition is needed at each parameter separately
fn cone_edge(n: &HSet, m: &HSet, par: Par) -> bool {
    let e = match (eta(n), eta(m)) {
        (Some(e), Some(_)) => e,
        _ => return false,
    };
    if n.g[0] <= 0 || n.g[0] * n.g[2] - n.g[1] * n.g[1] <= 0 || m.g[0] <= 0 || m.g[0] * m.g[2] - m.g[1] * m.g[1] <= 0 {
        return false;
    }
    let (a0, c0) = (par.a.lo - par.da.lo, par.c.lo - par.dc.lo);
    'outer: for ns in [1i128, 2, 4] {
        for i in 0..ns {
            for j in 0..ns {
                let al = par.a.lo + (par.a.hi - par.a.lo) * i / ns;
                let ah = par.a.lo + (par.a.hi - par.a.lo) * (i + 1) / ns;
                let cl = par.c.lo + (par.c.hi - par.c.lo) * j / ns;
                let ch = par.c.lo + (par.c.hi - par.c.lo) * (j + 1) / ns;
                let sub = Par { a: Iv::new(al, ah), c: Iv::new(cl, ch), da: Iv::new(al - a0, ah - a0), dc: Iv::new(cl - c0, ch - c0), steps: par.steps };
                if !cone_edge_box(n, m, sub, e) {
                    continue 'outer;
                }
            }
        }
        return true;
    }
    false
}
// condition (R) on a cell
fn region_cell(s: &HSet, zc: [Iv; 3], par: Par, depth: u32) -> bool {
    let x = xbox(s, zc, par);
    let det = x[0].mul(x[1]).sub(x[2].sqr());
    if x[0].lo > 0 && x[1].lo > 0 && det.lo > 0 && x[0].hi <= 23 * ONE / 16 && x[1].hi <= 21 * ONE / 8 {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let h = split(zc);
    region_cell(s, h[0], par, depth - 1) && region_cell(s, h[1], par, depth - 1)
}
// N and M disjoint at every parameter of the box: every x of N has |B_m (x - x_m)|_inf > 1.
// x - x_m = (x_n - x_m) + (va_n - va_m)(alpha - alpha0) + (vc_n - vc_m)(c - c0) + A_n z
fn disjoint_cell(n: &HSet, m: &HSet, zc: [Iv; 3], par: Par, depth: u32) -> bool {
    let mut x = [Iv::pt(0); 3];
    for l in 0..3 {
        let mut v = Iv::pt(n.x[l] - m.x[l]).add(Iv::pt(n.va[l] - m.va[l]).mul(par.da)).add(Iv::pt(n.vc[l] - m.vc[l]).mul(par.dc));
        for k in 0..3 {
            v = v.add(Iv::pt(n.a[l][k]).mul(zc[k]));
        }
        x[l] = v;
    }
    for i in 0..3 {
        let mut v = Iv::pt(0);
        for l in 0..3 {
            v = v.add(Iv::pt(m.b[i][l]).mul(x[l]));
        }
        if v.lo > ONE || v.hi < -ONE {
            return true;
        }
    }
    if depth == 0 {
        return false;
    }
    let h = split(zc);
    disjoint_cell(n, m, h[0], par, depth - 1) && disjoint_cell(n, m, h[1], par, depth - 1)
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
    let par = Par { steps: w.steps, ..par_box(w.alo, w.ahi, w.clo, w.chi) };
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
    // (C)
    {
        let badc = w.edges.iter().filter(|&&(i, j)| !cone_edge(&w.sets[i], &w.sets[j], par)).count();
        out!(quiet, "(C) cone conditions: {} checked, {} failed", w.edges.len(), badc);
        ok &= badc == 0;
    }
    // (R)
    let mut badr = 0;
    for s in &w.sets {
        let good = match eta(s) {
            Some(e) => {
                let full = Iv::new(-ONE - e, ONE + e);
                region_cell(s, [full, full, full], par, 12)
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
                    disjoint_cell(&w.sets[i], &w.sets[m], [full, full, full], par, 12)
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
    out!(quiet, "(G) for the map R^{}: cycle of {} relation(s) through set 0, loops through set 0 with {:?} relations: {}", w.steps, w.period, loops, if shape { "ok" } else { "FAILS" });
    ok &= shape;
    // lengths counted in steps of R
    let loops: Vec<usize> = loops.iter().map(|l| l * w.steps).collect();
    let wperiod = w.period * w.steps;
    if shape {
        // entropy: h >= log x where x^-period + sum_l x^-l = 1 ; find a lower bound of the root by bisection (report only)
        let f = |x: f64| x.powi(-(wperiod as i32)) + loops.iter().map(|&l| x.powi(-(l as i32))).sum::<f64>();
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
        let big = *loops.iter().max().unwrap().max(&wperiod);
        let mut lhs = pw(big - wperiod).lo;
        for &l in &loops {
            lhs += pw(big - l).lo;
        }
        let good = lhs >= pw(big).hi;
        out!(quiet, "    entropy: X = {} / 2^{SH} (about {:.9}) satisfies X^-{} + sum X^-l >= 1: {}; log X is about {:.6}", xq, xq as f64 / ONE as f64, wperiod, good, (xq as f64 / ONE as f64).ln());
        ok &= good;
        xbest = xq;
    }
    out!(quiet, "{}", if ok { "PASS" } else { "FAIL" });
    (ok, loops, xbest)
}


// ---------------------------------------------------------------- families of witnesses over a rectangle of parameters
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
// search (not part of the proof): tile the rectangle [alo, ahi] x [clo, chi] and build one witness with moving
// centres per tile, splitting a tile in two on failure
fn grid(dir: &str, r: [i128; 4], wa: i128, wc: i128) {
    std::fs::create_dir_all(dir).unwrap();
    let configs: [(f64, usize); 6] = [(5e-4, 0), (1e-3, 0), (2.5e-4, 0), (7e-4, 0), (5e-4, 1), (1e-3, 1)];
    let cuts = |lo: i128, hi: i128, w: i128| -> Vec<i128> {
        let n = ((hi - lo + w - 1) / w).max(1);
        (0..=n).map(|i| lo + (hi - lo) * i / n).collect()
    };
    let (ca, cc) = (cuts(r[0], r[1], wa), cuts(r[2], r[3], wc));
    let mut stack: Vec<([i128; 4], u32)> = Vec::new();
    for i in 0..ca.len() - 1 {
        for j in 0..cc.len() - 1 {
            stack.push(([ca[i], ca[i + 1], cc[j], cc[j + 1]], 0));
        }
    }
    let (mut done, mut failed) = (0, 0);
    while let Some((t, depth)) = stack.pop() {
        let path = format!("{}/g-{}-{}-{}-{}.txt", dir, t[0], t[1], t[2], t[3]);
        let mut good = std::path::Path::new(&path).exists();
        for &(rho, skip) in &configs {
            if good {
                break;
            }
            let args: Vec<String> = [
                path.as_str(), "--steps", "5", "--alpha-fix", &t[0].to_string(), &t[1].to_string(), "--c-fix", &t[2].to_string(), &t[3].to_string(),
                "--rho-u", &rho.to_string(), "--rho-s", &rho.to_string(), "--skip", &skip.to_string(), "--quiet",
            ].iter().map(|s| s.to_string()).collect();
            build::run(&args);
            if std::path::Path::new(&path).exists() {
                if verify_full(&path, true).0 {
                    good = true;
                } else {
                    let _ = std::fs::remove_file(&path);
                }
            }
        }
        if good {
            done += 1;
            if done % 100 == 0 {
                eprintln!("{} witnesses, {} tiles waiting, at ({:.5}, {:.5})", done, stack.len(), t[0] as f64 / ONE as f64, t[2] as f64 / ONE as f64);
            }
        } else if depth < 10 {
            // split the side that is longer relative to the starting tile
            if (t[1] - t[0]) * wc >= (t[3] - t[2]) * wa {
                let mid = (t[0] + t[1]) / 2;
                stack.push(([t[0], mid, t[2], t[3]], depth + 1));
                stack.push(([mid, t[1], t[2], t[3]], depth + 1));
            } else {
                let mid = (t[2] + t[3]) / 2;
                stack.push(([t[0], t[1], t[2], mid], depth + 1));
                stack.push(([t[0], t[1], mid, t[3]], depth + 1));
            }
        } else {
            failed += 1;
            eprintln!("NO WITNESS for {:?} (about {:.7}, {:.7})", t, t[0] as f64 / ONE as f64, t[2] as f64 / ONE as f64);
        }
    }
    eprintln!("grid: {} witnesses, {} tiles without witness", done, failed);
}

// the proof for a rectangle of parameters: every witness of <dir> has format 3 with cones, is for R^5 with a
// fixed set 0 and one loop, passes, and the parameter boxes tile [alo, ahi] x [clo, chi].
// Tiling: every box lies in the rectangle, two boxes never overlap in their interiors, and the areas add up to
// the area of the rectangle; a finite union of closed boxes of full measure in the rectangle is the rectangle.
const LMIN: usize = 35;
const LMAX: usize = 75;
fn verify_grid(dir: &str, q: [(i128, i128); 4]) -> bool {
    let r = [rat_floor(q[0].0, q[0].1), rat_ceil(q[1].0, q[1].1), rat_floor(q[2].0, q[2].1), rat_ceil(q[3].0, q[3].1)];
    let mut names: Vec<String> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).filter(|n| n.ends_with(".txt")).collect();
    names.sort();
    let mut tiles: Vec<[i128; 4]> = Vec::new();
    let mut ok = true;
    let mut hist: std::collections::BTreeMap<usize, (usize, i128)> = std::collections::BTreeMap::new();
    let (mut nsets, mut nedges) = (0usize, 0usize);
    let xmin = exp_upper(27, 1000);
    let xmin60 = exp_upper(319, 10000);
    for n in &names {
        let path = format!("{}/{}", dir, n);
        let w = read_witness(&path);
        let (pass, loops, x) = verify_full(&path, true);
        if !pass || loops.len() != 1 {
            println!("  {} FAILS", n);
            ok = false;
            continue;
        }
        let l = loops[0];
        let nn = w.sets.len();
        let mut want: Vec<(usize, usize)> = vec![(0, 0)];
        for i in 0..nn {
            want.push((i, (i + 1) % nn));
        }
        let mut have = w.edges.clone();
        have.sort();
        want.sort();
        if w.steps != 5 || w.period != 1 || l != 5 * nn || l < LMIN || l > LMAX || x < xmin || (l <= 60 && x < xmin60) || have != want {
            println!("  {}: not of the stated form", n);
            ok = false;
            continue;
        }
        nsets += w.sets.len();
        nedges += w.edges.len();
        let e = hist.entry(l).or_insert((0, x));
        e.0 += 1;
        e.1 = e.1.min(x);
        tiles.push([w.alo, w.ahi, w.clo, w.chi]);
    }
    let mut inside = true;
    let mut area = 0i128;
    for t in &tiles {
        inside &= r[0] <= t[0] && t[0] < t[1] && t[1] <= r[1] && r[2] <= t[2] && t[2] < t[3] && t[3] <= r[3];
        area += (t[1] - t[0]) * (t[3] - t[2]);
    }
    // overlaps: sort by alpha and compare each box with the later ones that start before it ends
    tiles.sort();
    let mut overlap = false;
    for i in 0..tiles.len() {
        for j in i + 1..tiles.len() {
            if tiles[j][0] >= tiles[i][1] {
                break;
            }
            overlap |= tiles[j][2] < tiles[i][3] && tiles[i][2] < tiles[j][3];
        }
    }
    let covered = inside && !overlap && area == (r[1] - r[0]) * (r[3] - r[2]);
    println!("directory {}: {} witnesses, {} sets, {} covering relations for R^5, each with its cone condition", dir, names.len(), nsets, nedges);
    println!("every witness passes (E), (C), (R), (D), (G), (X), is for R^5 with n sets, 7 <= n <= 15, and the pairs (0,0), (0,1), ..., (n-2,n-1), (n-1,0), and has X >= {} / 2^{} >= exp(0.027), and X >= {} / 2^{} >= exp(0.0319) when n <= 12: {}", xmin, SH, xmin60, SH, ok);
    println!("the parameter boxes lie in the rectangle: {}; no two overlap: {}; their areas add up to the area of the rectangle: {}", inside, !overlap, area == (r[1] - r[0]) * (r[3] - r[2]));
    println!("the parameter boxes tile [{}/{}, {}/{}] x [{}/{}, {}/{}]: {}", q[0].0, q[0].1, q[1].0, q[1].1, q[2].0, q[2].1, q[3].0, q[3].1, covered);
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
        Some("grid") => {
            let q: Vec<(i128, i128)> = (3..7).map(|i| parse_rat(&args[i])).collect();
            let w = |i: usize| (args[i].parse::<f64>().unwrap() * ONE as f64) as i128;
            grid(&args[2], [rat_floor(q[0].0, q[0].1), rat_ceil(q[1].0, q[1].1), rat_floor(q[2].0, q[2].1), rat_ceil(q[3].0, q[3].1)], w(7), w(8));
        }
        Some("verify-grid") => {
            let q: Vec<(i128, i128)> = (3..7).map(|i| parse_rat(&args[i])).collect();
            let ok = verify_grid(&args[2], [q[0], q[1], q[2], q[3]]);
            std::process::exit(if ok { 0 } else { 1 });
        }
        _ => {
            eprintln!("usage: verify <witness> | verify-grid <dir> <alpha-lo> <alpha-hi> <c-lo> <c-hi> | build <out> [options] | grid <dir> <alpha-lo> <alpha-hi> <c-lo> <c-hi> <tile width in alpha> <tile width in c>");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn samples() -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir("witnesses-grid").unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        names.sort();
        [0, names.len() / 2, names.len() - 1].iter().map(|&i| format!("witnesses-grid/{}", names[i])).collect()
    }
    fn tmp(tag: &str) -> String {
        std::env::temp_dir().join(format!("gd-shoe-{}-{}.txt", tag, std::process::id())).to_str().unwrap().to_string()
    }
    // three witnesses of the archive pass; each damaged copy fails
    #[test]
    fn archived_witnesses_pass_and_damaged_ones_fail() {
        for name in samples() {
            assert!(verify(&name));
            let t = tmp("damaged");
            // move the centre of one set of the loop by 2^-9 along s1: a covering relation must fail
            let mut w = read_witness(&name);
            w.sets[3].x[0] += ONE >> 9;
            write_witness(&w, &t);
            assert!(!verify(&t));
            // drop the marker: the graph test must fail
            let mut w = read_witness(&name);
            w.markers.clear();
            write_witness(&w, &t);
            assert!(!verify(&t));
            // a cone form that is not positive definite, then one that is too weak: the cone test must fail
            let mut w = read_witness(&name);
            w.sets[2].g[1] = 2 * w.sets[2].g[0].max(w.sets[2].g[2]);
            write_witness(&w, &t);
            assert!(!verify(&t));
            let mut w = read_witness(&name);
            for c in 0..3 {
                w.sets[0].g[c] /= 4;
            }
            write_witness(&w, &t);
            assert!(!verify(&t));
            // forget that the centres move: with a parameter box of positive size a relation must fail
            let mut w = read_witness(&name);
            for s in w.sets.iter_mut() {
                s.va = [0; 3];
                s.vc = [0; 3];
            }
            write_witness(&w, &t);
            assert!(!verify(&t));
        }
    }
    // the interval matrix test for positive definiteness
    #[test]
    fn posdef_accepts_and_rejects() {
        let m = |d: [i128; 3], o: i128, r: i128| -> [[Iv; 3]; 3] {
            let mut p = [[Iv::new(o * ONE / 100 - r, o * ONE / 100 + r); 3]; 3];
            for i in 0..3 {
                p[i][i] = Iv::new(d[i] * ONE / 100 - r, d[i] * ONE / 100 + r);
            }
            p
        };
        assert!(posdef(&m([100, 2000, 300], 20, ONE / 1000))); // diagonally dominant after scaling
        assert!(!posdef(&m([100, 100, 100], 100, 0))); // singular: all entries equal
        assert!(!posdef(&m([100, 100, -1], 0, 0)));
        assert!(!posdef(&m([100, 100, 100], 60, ONE / 2))); // too wide
    }
    #[test]
    fn exp_bound_is_an_upper_bound() {
        for &(n, d) in &[(27i128, 1000i128), (417, 10000), (1, 2), (0, 1)] {
            let e = exp_upper(n, d) as f64 / ONE as f64;
            let t = (n as f64 / d as f64).exp();
            assert!(e >= t && e - t < 1e-7);
        }
    }
    // set 0 must have exactly two outgoing pairs: a pair listed twice is rejected by the graph test
    #[test]
    fn extra_edge_from_set_zero_is_rejected() {
        let mut w = read_witness(&samples()[0]);
        w.edges.push((0, 1)); // listed twice: every covering relation still holds, only the graph test can fail
        let t = tmp("extra-edge");
        write_witness(&w, &t);
        assert!(!verify(&t));
    }
    // five steps at once: the enclosure of R^5 contains the floating-point image of sample points of a set
    #[test]
    fn five_step_enclosure_contains_point_images() {
        let w = read_witness(&samples()[1]);
        let par = Par { steps: w.steps, ..par_box(w.alo, w.ahi, w.clo, w.chi) };
        let (n, m) = (&w.sets[0], &w.sets[1]);
        let full = Iv::new(-ONE, ONE);
        let y = image(n, m, [full, full, full], par);
        let f = |v: i128| v as f64 / ONE as f64;
        for &(z, pa, pc) in &[([0.3, -0.7, 0.9], 0.0, 0.0), ([-1.0, 1.0, -1.0], 1.0, 1.0), ([1.0, 0.2, -0.4], 0.0, 1.0), ([0.0, 0.0, 0.0], 1.0, 0.0)] {
            let (al, cc) = (f(w.alo) + pa * f(w.ahi - w.alo), f(w.clo) + pc * f(w.chi - w.clo));
            let (da, dc) = (al - f((w.alo + w.ahi) >> 1), cc - f((w.clo + w.chi) >> 1));
            let mut x = [0.0; 3];
            for i in 0..3 {
                x[i] = f(n.x[i]) + f(n.va[i]) * da + f(n.vc[i]) * dc + (0..3).map(|k| f(n.a[i][k]) * z[k]).sum::<f64>();
            }
            for _ in 0..w.steps {
                x = build::rmap(x, al, cc);
            }
            for i in 0..3 {
                let yi: f64 = (0..3).map(|l| f(m.b[i][l]) * (x[l] - f(m.x[l]) - f(m.va[l]) * da - f(m.vc[l]) * dc)).sum();
                assert!(f(y[i].lo) - 1e-6 <= yi && yi <= f(y[i].hi) + 1e-6, "{} {} {:?}", i, yi, y[i]);
            }
        }
    }
    fn q(n: i128, d: i128) -> i128 {
        n * ONE / d
    }
    // floating-point evaluation of R at three points, compared with the interval map (tolerance 1e-9)
    #[test]
    fn enclosure_contains_point_values() {
        let par = par_box(q(19, 20), q(19, 20), q(1, 3), q(1, 3));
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
    fn parameter_derivatives_match_differences() {
        let x = [Iv::pt(q(73, 100)), Iv::pt(q(13, 10)), Iv::pt(-q(1, 5))];
        let (a0, c0) = (q(19, 20), q(1, 3));
        let (ra, rc) = dpar(x, par_box(a0, a0, c0, c0));
        let h = 1i128 << 20;
        let (ap, am) = (map(x, par_box(a0 + h, a0 + h, c0, c0)), map(x, par_box(a0 - h, a0 - h, c0, c0)));
        let (cp, cm) = (map(x, par_box(a0, a0, c0 + h, c0 + h)), map(x, par_box(a0, a0, c0 - h, c0 - h)));
        for i in 0..3 {
            let da = (ap[i].lo - am[i].lo) as f64 / (2.0 * h as f64);
            let dc = (cp[i].lo - cm[i].lo) as f64 / (2.0 * h as f64);
            assert!((da - ra[i].lo as f64 / ONE as f64).abs() < 1e-5, "alpha {} {}", i, da);
            assert!((dc - rc[i].lo as f64 / ONE as f64).abs() < 1e-5, "c {} {}", i, dc);
        }
    }
    #[test]
    fn jacobian_matches_differences() {
        let par = par_box(q(19, 20), q(19, 20), q(1, 3), q(1, 3));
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
