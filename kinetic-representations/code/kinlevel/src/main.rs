//! kinlevel: exact classification of a stoichiometric compatibility class
//! {y >= 0 : W y = W y0} into the three levels of the paper, in exact rational arithmetic.
//!
//! Input file format (one item per line, `#` starts a comment):
//!   name: <text>
//!   species: A B C ...
//!   W: (followed by d lines of m rationals, the conservation-law matrix)
//!   y0: <m positive rationals>   (a positive state of the class)
//!
//! Output: elementary conservation laws (support-minimal vectors of the row space of W), their
//! totals on the class, the numbers B_c of eq. (BL), the vertices, facet structure, and the levels:
//!   (ii)  no elementary law has total 0  <=> facet arrangement simple (Prop. stoich)
//!   (iii) every vertex has exactly d positive coordinates (description nondegenerate)
//!   (i)   test (eq:test) on a basis J of the rows of G (meaningful when all species are facets)
//! and the degree bound D_P of Thm. upper (sum of the d largest beta_c = ceil(B_c)+1).

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;
use std::env;
use std::fs;

type Q = BigRational;

fn parse_q(s: &str) -> Q {
    if let Some((a, b)) = s.split_once('/') {
        Q::new(a.trim().parse::<BigInt>().unwrap(), b.trim().parse::<BigInt>().unwrap())
    } else {
        Q::from_integer(s.trim().parse::<BigInt>().unwrap())
    }
}

/// Reduced row echelon form; returns (rref, pivot columns).
fn rref(mut a: Vec<Vec<Q>>) -> (Vec<Vec<Q>>, Vec<usize>) {
    let rows = a.len();
    if rows == 0 {
        return (a, vec![]);
    }
    let cols = a[0].len();
    let mut piv = vec![];
    let mut r = 0;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(p) = (r..rows).find(|&i| !a[i][c].is_zero()) else { continue };
        a.swap(r, p);
        let inv = Q::one() / a[r][c].clone();
        for j in 0..cols {
            a[r][j] = &a[r][j] * &inv;
        }
        for i in 0..rows {
            if i != r && !a[i][c].is_zero() {
                let f = a[i][c].clone();
                for j in 0..cols {
                    let t = &f * &a[r][j];
                    a[i][j] = &a[i][j] - &t;
                }
            }
        }
        piv.push(c);
        r += 1;
    }
    a.truncate(r);
    (a, piv)
}

/// Basis of the right kernel {x : A x = 0} of a rows x cols matrix (columns of the result as Vecs).
fn kernel(a: &[Vec<Q>], cols: usize) -> Vec<Vec<Q>> {
    let (r, piv) = rref(a.to_vec());
    let free: Vec<usize> = (0..cols).filter(|c| !piv.contains(c)).collect();
    let mut out = vec![];
    for &f in &free {
        let mut x = vec![Q::zero(); cols];
        x[f] = Q::one();
        for (i, &p) in piv.iter().enumerate() {
            x[p] = -r[i][f].clone();
        }
        out.push(x);
    }
    out
}

fn rank(a: &[Vec<Q>]) -> usize {
    if a.is_empty() {
        return 0;
    }
    rref(a.to_vec()).1.len()
}

/// Solve the square system M x = rhs; None if singular.
fn solve(m: &[Vec<Q>], rhs: &[Q]) -> Option<Vec<Q>> {
    let n = m.len();
    let aug: Vec<Vec<Q>> = (0..n)
        .map(|i| {
            let mut r = m[i].clone();
            r.push(rhs[i].clone());
            r
        })
        .collect();
    let (r, piv) = rref(aug);
    if piv.len() < n || piv.iter().any(|&p| p >= n) {
        return None;
    }
    Some((0..n).map(|i| r[i][n].clone()).collect())
}

fn subsets(m: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = vec![];
    let mut cur = vec![];
    fn rec(start: usize, m: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..m {
            cur.push(i);
            rec(i + 1, m, k, cur, out);
            cur.pop();
        }
    }
    rec(0, m, k, &mut cur, &mut out);
    out
}

/// Scale a rational vector to a primitive integer vector whose first nonzero entry is positive.
fn normalize(v: &[Q]) -> Vec<BigInt> {
    let mut l = BigInt::one();
    for x in v {
        l = l.lcm(x.denom());
    }
    let ints: Vec<BigInt> = v.iter().map(|x| (x * Q::from_integer(l.clone())).to_integer()).collect();
    let mut g = BigInt::zero();
    for x in &ints {
        g = g.gcd(x);
    }
    let mut ints: Vec<BigInt> = ints.into_iter().map(|x| x / &g).collect();
    if let Some(f) = ints.iter().find(|x| !x.is_zero()) {
        if f.is_negative() {
            ints = ints.into_iter().map(|x| -x).collect();
        }
    }
    ints
}

fn ceil(q: &Q) -> BigInt {
    q.ceil().to_integer()
}

fn main() {
    let path = env::args().nth(1).expect("usage: kinlevel <file>");
    let text = fs::read_to_string(&path).unwrap();
    let mut name = String::new();
    let mut species: Vec<String> = vec![];
    let mut w: Vec<Vec<Q>> = vec![];
    let mut y0: Vec<Q> = vec![];
    let mut in_w = false;
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap().trim();
        if line.is_empty() {
            continue;
        }
        if let Some(s) = line.strip_prefix("name:") {
            name = s.trim().to_string();
            in_w = false;
        } else if let Some(s) = line.strip_prefix("species:") {
            species = s.split_whitespace().map(String::from).collect();
            in_w = false;
        } else if line.starts_with("W:") {
            in_w = true;
        } else if let Some(s) = line.strip_prefix("y0:") {
            y0 = s.split_whitespace().map(parse_q).collect();
            in_w = false;
        } else if in_w {
            w.push(line.split_whitespace().map(parse_q).collect());
        }
    }
    let m = species.len();
    assert!(w.iter().all(|r| r.len() == m) && y0.len() == m, "dimension mismatch");
    assert!(y0.iter().all(|x| x.is_positive()), "y0 must be positive");
    // independent rows of W
    let (wr, _) = rref(w.clone());
    let w = wr;
    let d = w.len();
    let n = m - d;
    let t: Vec<Q> = w.iter().map(|r| r.iter().zip(&y0).map(|(a, b)| a * b).sum()).collect();
    println!("== {name}");
    println!("species {m}, independent conservation laws d = {d}, dimension n = {n}");

    // G: kernel of W, as an m x n matrix (rows = species)
    let kb = kernel(&w, m);
    let g: Vec<Vec<Q>> = (0..m).map(|i| kb.iter().map(|v| v[i].clone()).collect()).collect();

    // elementary conservation laws: unique (up to scale) vectors of row(W) vanishing on d-1 coords
    let mut laws: BTreeSet<Vec<BigInt>> = BTreeSet::new();
    for z in subsets(m, d.saturating_sub(1)) {
        // xi^T W_Z = 0  <=>  W_Z^T xi = 0
        let wzt: Vec<Vec<Q>> = z.iter().map(|&c| (0..d).map(|r| w[r][c].clone()).collect()).collect();
        let ker = if z.is_empty() { (0..d).map(|i| { let mut e = vec![Q::zero(); d]; e[i] = Q::one(); e }).collect() } else { kernel(&wzt, d) };
        if ker.len() != 1 {
            continue;
        }
        let xi = &ker[0];
        let c: Vec<Q> = (0..m).map(|j| (0..d).map(|r| &xi[r] * &w[r][j]).sum()).collect();
        laws.insert(normalize(&c));
    }
    // keep support-minimal ones
    let supp = |c: &Vec<BigInt>| -> BTreeSet<usize> { (0..m).filter(|&i| !c[i].is_zero()).collect() };
    let all: Vec<Vec<BigInt>> = laws.into_iter().collect();
    let laws: Vec<Vec<BigInt>> = all
        .iter()
        .filter(|c| !all.iter().any(|o| o != *c && supp(o).is_subset(&supp(c)) && supp(o) != supp(c)))
        .cloned()
        .collect();

    // vertices: basic feasible solutions
    let mut verts: Vec<Vec<Q>> = vec![];
    for b in subsets(m, d) {
        let wb: Vec<Vec<Q>> = (0..d).map(|r| b.iter().map(|&c| w[r][c].clone()).collect()).collect();
        if let Some(yb) = solve(&wb, &t) {
            if yb.iter().all(|x| !x.is_negative()) {
                let mut y = vec![Q::zero(); m];
                for (k, &c) in b.iter().enumerate() {
                    y[c] = yb[k].clone();
                }
                if !verts.contains(&y) {
                    verts.push(y);
                }
            }
        }
    }
    println!("vertices: {}", verts.len());

    // elementary laws, totals, B_c
    println!("elementary conservation laws (support-minimal vectors of row(W)):");
    let mut level2 = true;
    let mut betas: Vec<BigInt> = vec![];
    for c in &laws {
        let cq: Vec<Q> = c.iter().map(|x| Q::from_integer(x.clone())).collect();
        let tau: Q = cq.iter().zip(&y0).map(|(a, b)| a * b).sum();
        let pos = c.iter().any(|x| x.is_positive());
        let neg = c.iter().any(|x| x.is_negative());
        let kind = if pos && neg { "mixed" } else { "sign-definite" };
        let terms: Vec<String> = (0..m)
            .filter(|&i| !c[i].is_zero())
            .map(|i| format!("{:+}*{}", c[i], species[i]))
            .collect();
        if tau.is_zero() {
            level2 = false;
            println!("  {}  [{kind}]  total = 0   <-- degenerate", terms.join(" "));
            continue;
        }
        // nu = c / tau; b_L = sum over nu_i < 0 of |nu_i| y_i ; B = max over vertices
        let mut bmax = Q::zero();
        for v in &verts {
            let s: Q = (0..m)
                .map(|i| {
                    let nu = &cq[i] / &tau;
                    if nu.is_negative() { -nu * &v[i] } else { Q::zero() }
                })
                .sum();
            if s > bmax {
                bmax = s;
            }
        }
        let beta = ceil(&bmax) + BigInt::one();
        println!("  {}  [{kind}]  total = {}   B_c = {}   beta_c = {}", terms.join(" "), tau, bmax, beta);
        betas.push(beta);
    }

    // facets
    let mut facet = vec![false; m];
    let mut faceverts: Vec<BTreeSet<usize>> = vec![];
    for i in 0..m {
        let vi: BTreeSet<usize> = (0..verts.len()).filter(|&k| verts[k][i].is_zero()).collect();
        let dim = if vi.is_empty() {
            -1
        } else {
            let base = &verts[*vi.iter().next().unwrap()];
            let diffs: Vec<Vec<Q>> = vi.iter().map(|&k| (0..m).map(|j| &verts[k][j] - &base[j]).collect()).collect();
            rank(&diffs) as i64
        };
        facet[i] = dim == n as i64 - 1;
        faceverts.push(vi);
        let st = if facet[i] { "facet" } else if dim < 0 { "redundant (never 0 on the class)" } else { "redundant (touches a face of lower dimension)" };
        println!("  species {:>4}: {}", species[i], st);
    }
    let distinct = (0..m).all(|i| (0..m).all(|j| i == j || !facet[i] || !facet[j] || faceverts[i] != faceverts[j]));
    let all_facets = facet.iter().all(|&f| f) && distinct;

    // level (iii): every vertex has exactly d positive coordinates
    let level3 = verts.iter().all(|v| v.iter().filter(|x| x.is_positive()).count() == d);

    // level (i): eq:test
    let mut level1 = None;
    for j in subsets(m, n) {
        let gj: Vec<Vec<Q>> = j.iter().map(|&i| g[i].clone()).collect();
        if rank(&gj) < n {
            continue;
        }
        // M = G_{J^c} G_J^{-1}: rows r with r G_J = G_i  <=> G_J^T r^T = G_i^T
        let gjt: Vec<Vec<Q>> = (0..n).map(|a| (0..n).map(|bb| gj[bb][a].clone()).collect()).collect();
        let jc: Vec<usize> = (0..m).filter(|i| !j.contains(i)).collect();
        let rows: Vec<Vec<Q>> = jc.iter().map(|&i| solve(&gjt, &g[i]).unwrap()).collect();
        let ok = (0..n).all(|col| {
            let nz: Vec<&Q> = rows.iter().map(|r| &r[col]).filter(|x| !x.is_zero()).collect();
            nz.len() == 1 && nz[0].is_negative()
        });
        level1 = Some(ok);
        break;
    }

    betas.sort();
    betas.reverse();
    let dp: BigInt = betas.iter().take(d).sum();
    println!("all species are distinct facets: {all_facets}");
    println!("level (ii)  [facet arrangement simple, no auxiliary species]: {level2}");
    println!("level (iii) [description nondegenerate, one auxiliary species]: {level3}");
    println!("level (i)   [eq:test, product of simplices]: {}", level1.map_or("n/a".into(), |b| b.to_string()));
    if level2 {
        println!("degree bound of Thm upper: delta_0 + D_P with D_P = {dp}");
    }
    if !all_facets {
        println!("note: not all species are distinct facets; only the sufficiency directions apply");
    }
    println!();
}
