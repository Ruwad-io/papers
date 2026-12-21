//! Checks the lemma "sums of lattice polynomials split into differences of
//! generalized-permutahedron support functions" (EL paper, lem:gp / thm:gpdich).
//! Exact integer arithmetic; deterministic xorshift RNG. No external crates.

#[derive(Clone, Copy)]
enum L { In(usize), Max(usize, usize), Min(usize, usize) }
#[derive(Clone, Copy)]
enum M { In(usize), Zero, Add(usize, usize), Max(usize, usize) }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn int(&mut self, lo: i64, hi: i64) -> i64 { lo + (self.next() % ((hi - lo + 1) as u64)) as i64 }
}

fn eval_l(c: &[L], w: &[i64]) -> Vec<i64> {
    let mut v: Vec<i64> = Vec::with_capacity(c.len());
    for g in c { let x = match *g { L::In(e) => w[e], L::Max(a, b) => v[a].max(v[b]), L::Min(a, b) => std::cmp::min(v[a], v[b]) }; v.push(x); }
    v
}
fn eval_m(c: &[M], w: &[i64]) -> Vec<i64> {
    let mut v: Vec<i64> = Vec::with_capacity(c.len());
    for g in c { let x = match *g { M::In(e) => w[e], M::Zero => 0, M::Add(a, b) => v[a] + v[b], M::Max(a, b) => v[a].max(v[b]) }; v.push(x); }
    v
}

/// The conversion of the paper: returns a (max,+) circuit and, for every lattice gate g, the indices (A_g, B_g).
fn split(c: &[L]) -> (Vec<M>, Vec<(usize, usize)>) {
    let mut m = vec![M::Zero];
    let mut ab = Vec::new();
    for g in c {
        let p = match *g {
            L::In(e) => { m.push(M::In(e)); (m.len() - 1, 0) }
            L::Max(a, b) | L::Min(a, b) => {
                let (aa, ba) = ab[a]; let (ab_, bb) = ab[b];
                m.push(M::Add(aa, bb)); let x = m.len() - 1;
                m.push(M::Add(ab_, ba)); let y = m.len() - 1;
                m.push(M::Max(x, y)); let mx = m.len() - 1;
                if let L::Max(..) = *g { m.push(M::Add(ba, bb)); (mx, m.len() - 1) }
                else { m.push(M::Add(aa, ab_)); (m.len() - 1, mx) }
            }
        };
        ab.push(p);
    }
    (m, ab)
}

/// Sum of several lattice outputs as one (max,+) pair.
fn sum_outputs(m: &mut Vec<M>, ab: &[(usize, usize)], outs: &[usize]) -> (usize, usize) {
    let (mut a, mut b) = ab[outs[0]];
    for &o in &outs[1..] { m.push(M::Add(a, ab[o].0)); a = m.len() - 1; m.push(M::Add(b, ab[o].1)); b = m.len() - 1; }
    (a, b)
}

/// Random point of the braid cone of the permutation perm: w[perm[0]] >= w[perm[1]] >= ...
fn cone_point(r: &mut Rng, perm: &[usize]) -> Vec<i64> {
    let mut w = vec![0i64; perm.len()]; let mut cur = r.int(-50, 50);
    for &e in perm { w[e] = cur; cur -= r.int(0, 6); }
    w
}
fn rand_perm(r: &mut Rng, n: usize) -> Vec<usize> { let mut p: Vec<usize> = (0..n).collect(); for i in (1..n).rev() { p.swap(i, r.below(i + 1)); } p }

/// Additivity of the (max,+) outputs on a braid cone: F(w+w') = F(w)+F(w') for w,w' in the same closed cone.
fn cone_additive(m: &[M], outs: &[usize], r: &mut Rng, n: usize, trials: usize) -> bool {
    for _ in 0..trials {
        let p = rand_perm(r, n); let w1 = cone_point(r, &p); let w2 = cone_point(r, &p);
        let s: Vec<i64> = w1.iter().zip(&w2).map(|(a, b)| a + b).collect();
        let (v1, v2, vs) = (eval_m(m, &w1), eval_m(m, &w2), eval_m(m, &s));
        for &o in outs { if vs[o] != v1[o] + v2[o] { return false; } }
    }
    true
}

fn kruskal_max(n: usize, w: &[i64], idx: &dyn Fn(usize, usize) -> usize) -> i64 {
    let mut edges = Vec::new();
    for u in 0..n { for v in u + 1..n { edges.push((w[idx(u, v)], u, v)); } }
    edges.sort_by(|a, b| b.0.cmp(&a.0));
    let mut par: Vec<usize> = (0..n).collect();
    fn find(p: &mut Vec<usize>, x: usize) -> usize { let mut x = x; while p[x] != x { p[x] = p[p[x]]; x = p[x]; } x }
    let mut tot = 0;
    for (c, u, v) in edges { let (a, b) = (find(&mut par, u), find(&mut par, v)); if a != b { par[a] = b; tot += c; } }
    tot
}

fn main() {
    let mut r = Rng(0x9E3779B97F4A7C15);
    // 1. Random lattice circuits.
    let (mut ok_val, mut ok_lin) = (true, true);
    for t in 0..300 {
        let nv = 3 + t % 6; let mut c: Vec<L> = (0..nv).map(L::In).collect();
        for _ in 0..40 { let a = r.below(c.len()); let b = r.below(c.len()); c.push(if r.next() % 2 == 0 { L::Max(a, b) } else { L::Min(a, b) }); }
        let (mut m, ab) = split(&c);
        let k = c.len(); let outs = [k - 1, k - 2, k - 3];
        let (a, b) = sum_outputs(&mut m, &ab, &outs);
        for _ in 0..50 {
            let w: Vec<i64> = (0..nv).map(|_| r.int(-100, 100)).collect();
            let lv = eval_l(&c, &w); let mv = eval_m(&m, &w);
            for g in 0..k { if mv[ab[g].0] - mv[ab[g].1] != lv[g] { ok_val = false; } }
            if mv[a] - mv[b] != outs.iter().map(|&o| lv[o]).sum::<i64>() { ok_val = false; }
        }
        let all: Vec<usize> = ab.iter().flat_map(|&(x, y)| [x, y]).chain([a, b]).collect();
        if !cone_additive(&m, &all, &mut r, nv, 40) { ok_lin = false; }
    }
    println!("random lattice circuits (300 circuits, 40 gates, 3 summed outputs): A-B correct = {ok_val}, every A_g,B_g additive on braid cones = {ok_lin}");

    // 2. Negative control: max(w0+w1, w2+w3) is not additive on braid cones.
    let ctrl = vec![M::In(0), M::In(1), M::In(2), M::In(3), M::Add(0, 1), M::Add(2, 3), M::Max(4, 5)];
    let mut found = false;
    for _ in 0..2000 { if !cone_additive(&ctrl, &[6], &mut r, 4, 1) { found = true; break; } }
    println!("negative control max(w0+w1,w2+w3): non-additivity on a braid cone detected = {found}");

    // 3. Maximum spanning tree of K_n via bottleneck squaring.
    for n in 3..=8usize {
        let mut id = vec![vec![usize::MAX; n]; n]; let mut ne = 0;
        for u in 0..n { for v in u + 1..n { id[u][v] = ne; id[v][u] = ne; ne += 1; } }
        let mut c: Vec<L> = (0..ne).map(L::In).collect();
        let mut b: Vec<Vec<usize>> = (0..n).map(|u| (0..n).map(|v| if u == v { usize::MAX } else { id[u][v] }).collect()).collect();
        let mut len = 1; 
        while len < n - 1 {
            let mut nb = b.clone();
            for u in 0..n { for v in u + 1..n {
                let mut cur = b[u][v];
                for z in 0..n { if z == u || z == v { continue; }
                    c.push(L::Min(b[u][z], b[z][v])); let mn = c.len() - 1;
                    c.push(L::Max(cur, mn)); cur = c.len() - 1; }
                nb[u][v] = cur; nb[v][u] = cur; } }
            b = nb; len *= 2;
        }
        let mut outs = Vec::new();
        for k in 1..n { let mut cur = b[k][0]; for j in 1..k { c.push(L::Max(cur, b[k][j])); cur = c.len() - 1; } outs.push(cur); }
        let (mut m, ab) = split(&c);
        let (a, bb) = sum_outputs(&mut m, &ab, &outs);
        let idx = |u: usize, v: usize| id[u][v];
        let mut ok = true;
        for _ in 0..2000 {
            let w: Vec<i64> = (0..ne).map(|_| r.int(-30, 30)).collect();
            let mv = eval_m(&m, &w);
            if mv[a] - mv[bb] != kruskal_max(n, &w, &idx) { ok = false; }
        }
        let lin = cone_additive(&m, &[a, bb], &mut r, ne, 300);
        let adds = m.iter().filter(|g| matches!(g, M::Add(..))).count();
        let maxs = m.iter().filter(|g| matches!(g, M::Max(..))).count();
        println!("spanning trees n={n}: lattice gates {}, (max,+) pair: {adds} additions, {maxs} binary max; T=A-B vs Kruskal on 2000 inputs: {ok}; A,B additive on braid cones (300 pairs): {lin}", c.len() - ne);
    }
}
