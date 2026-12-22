// Floating-point search of a witness. Nothing here is part of the proof.
macro_rules! say {
    ($q:expr, $($t:tt)*) => { if !$q { eprintln!($($t)*); } };
}
use super::{write_witness, HSet, Witness, ONE};

type V = [f64; 3];
type M = [[f64; 3]; 3];

pub fn rmap(x: V, a: f64, c: f64) -> V {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let (e1, e2) = (s1 - 1.0, s2 - 1.5);
    let (p, q, r, t) = (1.0 - a * e1, -a * c * e2, -a * c * e1, 1.0 - a * e2);
    [
        p * p * s1 + 2.0 * p * q * b + q * q * s2,
        r * r * s1 + 2.0 * r * t * b + t * t * s2,
        p * r * s1 + (p * t + q * r) * b + q * t * s2,
    ]
}
fn rjac(x: V, a: f64, c: f64) -> M {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let (e1, e2) = (s1 - 1.0, s2 - 1.5);
    let ac = a * c;
    let (p, q, r, t) = (1.0 - a * e1, -ac * e2, -ac * e1, 1.0 - a * e2);
    let (ps1qb, pbqs2, rs1tb, rbts2) = (p * s1 + q * b, p * b + q * s2, r * s1 + t * b, r * b + t * s2);
    [
        [p * p - 2.0 * a * ps1qb, q * q - 2.0 * ac * pbqs2, 2.0 * p * q],
        [r * r - 2.0 * ac * rs1tb, t * t - 2.0 * a * rbts2, 2.0 * r * t],
        [p * r - a * rs1tb - ac * ps1qb, q * t - a * pbqs2 - ac * rbts2, p * t + q * r],
    ]
}
// dR/dalpha and dR/dc
fn rpar(x: V, a: f64, c: f64) -> (V, V) {
    let (s1, s2, b) = (x[0], x[1], x[2]);
    let (e1, e2) = (s1 - 1.0, s2 - 1.5);
    let ac = a * c;
    let (p, q, r, t) = (1.0 - a * e1, -ac * e2, -ac * e1, 1.0 - a * e2);
    let (ps1qb, pbqs2, rs1tb, rbts2) = (p * s1 + q * b, p * b + q * s2, r * s1 + t * b, r * b + t * s2);
    (
        [
            -2.0 * (ps1qb * e1 + pbqs2 * c * e2),
            -2.0 * (rs1tb * c * e1 + rbts2 * e2),
            -(rs1tb * e1 + rbts2 * c * e2 + ps1qb * c * e1 + pbqs2 * e2),
        ],
        [-2.0 * pbqs2 * a * e2, -2.0 * rs1tb * a * e1, -(rbts2 * a * e2 + ps1qb * a * e1)],
    )
}
fn mv(m: &M, v: V) -> V {
    [
        m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
        m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
        m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
    ]
}
fn mm(a: &M, b: &M) -> M {
    let mut c = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                c[i][j] += a[i][k] * b[k][j];
            }
        }
    }
    c
}
fn tr(a: &M) -> M {
    let mut c = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = a[j][i];
        }
    }
    c
}
fn inv(m: &M) -> M {
    let d = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let mut c = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let (i1, i2, j1, j2) = ((i + 1) % 3, (i + 2) % 3, (j + 1) % 3, (j + 2) % 3);
            c[j][i] = (m[i1][j1] * m[i2][j2] - m[i1][j2] * m[i2][j1]) / d;
        }
    }
    c
}
fn dot(a: V, b: V) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}
fn norm(a: V) -> f64 {
    dot(a, a).sqrt()
}
fn sc(a: V, s: f64) -> V {
    [a[0] * s, a[1] * s, a[2] * s]
}
fn add(a: V, b: V) -> V {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}
fn sub(a: V, b: V) -> V {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}
fn cols(a: V, b: V, c: V) -> M {
    [[a[0], b[0], c[0]], [a[1], b[1], c[1]], [a[2], b[2], c[2]]]
}
const ID: M = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];

struct Sys {
    a: f64,
    c: f64,
    k: usize,
}
impl Sys {
    fn f(&self, mut x: V, n: usize) -> V {
        for _ in 0..n {
            x = rmap(x, self.a, self.c);
        }
        x
    }
    fn df(&self, mut x: V, n: usize) -> (V, M) {
        let mut m = ID;
        for _ in 0..n {
            m = mm(&rjac(x, self.a, self.c), &m);
            x = rmap(x, self.a, self.c);
        }
        (x, m)
    }
}

// a box in floating point: x = centre + A z
#[derive(Clone)]
struct FBox {
    x: V,
    a: M,
    va: V, // derivative of the centre with respect to alpha, and to c
    vc: V,
}

fn tofix(v: f64) -> i128 {
    (v * ONE as f64).round() as i128
}
fn to_hset(b: &FBox) -> HSet {
    let bi = inv(&b.a);
    let mut h = HSet { x: [0; 3], va: [0; 3], vc: [0; 3], g: [0; 3], b: [[0; 3]; 3], a: [[0; 3]; 3] };
    let mut bq = [[0.0; 3]; 3];
    for i in 0..3 {
        h.x[i] = tofix(b.x[i]);
        h.va[i] = tofix(b.va[i]);
        h.vc[i] = tofix(b.vc[i]);
        for j in 0..3 {
            h.b[i][j] = tofix(bi[i][j]);
            bq[i][j] = h.b[i][j] as f64 / ONE as f64;
        }
    }
    let ai = inv(&bq);
    for i in 0..3 {
        for j in 0..3 {
            h.a[i][j] = tofix(ai[i][j]);
        }
    }
    h
}

// sampled margins of the covering n => m ; returns (min margin of entry coords inside |y1|<=1, min |y1| on faces - 1)
fn sample_edge(s: &Sys, n: &FBox, m: &FBox) -> (f64, f64) {
    let bi = inv(&m.a);
    let g = 8;
    let mut worst_in = f64::INFINITY;
    let mut worst_face = f64::INFINITY;
    let mut sl = 0.0;
    let mut sr = 0.0;
    for i in 0..=g {
        for j in 0..=g {
            for k in 0..=g {
                let z = [-1.0 + 2.0 * i as f64 / g as f64, -1.0 + 2.0 * j as f64 / g as f64, -1.0 + 2.0 * k as f64 / g as f64];
                let x = add(n.x, mv(&n.a, z));
                let y = mv(&bi, sub(rmap(x, s.a, s.c), m.x));
                if y[0].abs() <= 1.0 {
                    worst_in = worst_in.min(1.0 - y[1].abs().max(y[2].abs()));
                }
                if i == 0 {
                    worst_face = worst_face.min(y[0].abs() - 1.0);
                    sl += y[0].signum();
                }
                if i == g {
                    worst_face = worst_face.min(y[0].abs() - 1.0);
                    sr += y[0].signum();
                }
            }
        }
    }
    let nf = ((g + 1) * (g + 1)) as f64;
    if (sl.abs() - nf).abs() > 0.5 || (sr.abs() - nf).abs() > 0.5 || sl * sr > 0.0 {
        worst_face = -1.0;
    }
    (worst_in, worst_face)
}

pub fn run(args: &[String]) {
    let out = &args[0];
    let get = |key: &str, def: f64| -> f64 {
        args.iter().position(|s| s == key).map(|i| args[i + 1].parse().unwrap()).unwrap_or(def)
    };
    let rho_u = get("--rho-u", 2e-3);
    let rho_s = get("--rho-s", 2e-3);
    let cap = get("--cap", 1.3);
    let nloops = get("--loops", 1.0) as usize;
    let half = get("--half-width", 0.0); // half width of the parameter box
    let (an, ad, cn, cd) = (get("--alpha-num", 19.0) as i128, get("--alpha-den", 20.0) as i128, 1i128, 3i128);
    let quiet = args.iter().any(|s| s == "--quiet");
    let skip = get("--skip", 0.0) as usize;
    // optional: parameter box given directly in fixed point (used by `chain`)
    let fixbox: Option<(i128, i128)> = args.iter().position(|s| s == "--alpha-fix").map(|i| (args[i + 1].parse().unwrap(), args[i + 2].parse().unwrap()));
    let acentre = match fixbox {
        Some((lo, hi)) => 0.5 * (lo as f64 + hi as f64) / ONE as f64,
        None => an as f64 / ad as f64,
    };
    let cbox: Option<(i128, i128)> = args.iter().position(|s| s == "--c-fix").map(|i| (args[i + 1].parse().unwrap(), args[i + 2].parse().unwrap()));
    let ccentre = match cbox {
        Some((lo, hi)) => 0.5 * (lo as f64 + hi as f64) / ONE as f64,
        None => cn as f64 / cd as f64,
    };
    let s = Sys { a: acentre, c: ccentre, k: 5 };
    let k = s.k;
    // periodic point by Newton
    let mut q0: V = [get("--x0", 0.733572), get("--x1", 1.254325), get("--x2", -0.192635)];
    // continuation in alpha from 19/20 (where the seed is known) to the target
    let target = s.a;
    let steps = 400;
    for st in 0..=steps {
        let sa = Sys { a: 0.95 + (target - 0.95) * st as f64 / steps as f64, c: 1.0 / 3.0 + (s.c - 1.0 / 3.0) * st as f64 / steps as f64, k };
        for _ in 0..30 {
            let (y, m) = sa.df(q0, k);
            let mut mi = m;
            for i in 0..3 {
                mi[i][i] -= 1.0;
            }
            let d = mv(&inv(&mi), sub(y, q0));
            q0 = sub(q0, d);
        }
    }
    let (_, m5) = s.df(q0, k);
    // unstable right and left eigenvectors by power iteration
    let mut u: V = [1.0, 0.3, 0.2];
    let mut l: V = [1.0, 0.3, 0.2];
    let mut lam = 0.0;
    for _ in 0..400 {
        let w = mv(&m5, u);
        lam = dot(w, u);
        u = sc(w, 1.0 / norm(w));
        let w = mv(&tr(&m5), l);
        l = sc(w, 1.0 / norm(w));
    }
    l = sc(l, 1.0 / dot(l, u));
    // stable plane = ker l ; basis e1, e2 ; restricted 2x2 matrix
    let e1 = {
        let t: V = if l[0].abs() < 0.9 * norm(l) { [1.0, 0.0, 0.0] } else { [0.0, 1.0, 0.0] };
        let v = sub(t, sc(u, dot(l, t)));
        sc(v, 1.0 / norm(v))
    };
    let e2 = {
        let t: V = [l[1] * e1[2] - l[2] * e1[1], l[2] * e1[0] - l[0] * e1[2], l[0] * e1[1] - l[1] * e1[0]];
        let v = sub(t, sc(u, dot(l, t)));
        sc(v, 1.0 / norm(v))
    };
    let basis = cols(u, e1, e2);
    let red = mm(&inv(&basis), &mm(&m5, &basis));
    let (ra, rb, rc, rd) = (red[1][1], red[1][2], red[2][1], red[2][2]);
    let disc = (ra - rd) * (ra - rd) + 4.0 * rb * rc;
    if disc <= 0.0 {
        say!(quiet, "complex stable pair");
        return;
    }
    let mu1 = 0.5 * (ra + rd + disc.sqrt());
    let mu2 = 0.5 * (ra + rd - disc.sqrt());
    let ev = |mu: f64| -> V {
        let (x, y) = if rb.abs() > 1e-12 { (rb, mu - ra) } else { (mu - rd, rc) };
        let v = add(sc(e1, x), sc(e2, y));
        sc(v, 1.0 / norm(v))
    };
    let (v1, v2) = (ev(mu1), ev(mu2));
    say!(quiet, "periodic point {:?}\nmultipliers {:.5} {:.5} {:.5}", q0, lam, mu1, mu2);
    // equalised frames along the periodic orbit
    let mut qs = vec![q0];
    let mut us = vec![u];
    let mut v1s = vec![v1];
    let mut v2s = vec![v2];
    for i in 0..k - 1 {
        let j = rjac(qs[i], s.a, s.c);
        qs.push(rmap(qs[i], s.a, s.c));
        us.push(sc(mv(&j, us[i]), lam.abs().powf(-1.0 / k as f64)));
        v1s.push(sc(mv(&j, v1s[i]), mu1.abs().powf(-1.0 / k as f64)));
        v2s.push(sc(mv(&j, v2s[i]), mu2.abs().powf(-1.0 / k as f64)));
    }
    // derivative of the periodic orbit with respect to the parameters
    let fz = 1.0;
    let mut vq: Vec<(V, V)> = Vec::new();
    {
        let (mut wa, mut wc) = ([0.0; 3], [0.0; 3]);
        for i in 0..k {
            let j = rjac(qs[i], s.a, s.c);
            let (ra, rc) = rpar(qs[i], s.a, s.c);
            wa = add(mv(&j, wa), ra);
            wc = add(mv(&j, wc), rc);
        }
        let mut im = m5;
        for i in 0..3 {
            for j in 0..3 {
                im[i][j] = (if i == j { 1.0 } else { 0.0 }) - m5[i][j];
            }
        }
        let imi = inv(&im);
        vq.push((sc(mv(&imi, wa), fz), sc(mv(&imi, wc), fz)));
        for i in 0..k - 1 {
            let j = rjac(qs[i], s.a, s.c);
            let (ra, rc) = rpar(qs[i], s.a, s.c);
            let (pa, pc) = vq[i];
            vq.push((add(mv(&j, pa), sc(ra, fz)), add(mv(&j, pc), sc(rc, fz))));
        }
    }
    let mut boxes: Vec<FBox> = Vec::new();
    for i in 0..k {
        boxes.push(FBox { x: qs[i], a: cols(sc(us[i], rho_u), sc(v1s[i], rho_s), sc(v2s[i], rho_s)), va: vq[i].0, vc: vq[i].1 });
    }
    let mut edges: Vec<(usize, usize)> = (0..k).map(|i| (i, (i + 1) % k)).collect();
    let mut markers = Vec::new();
    let mut loops: Vec<(usize, usize)> = Vec::new();
    // homoclinic points: x(t) = q0 + t u, sign changes of g_n(t) = l.(F^n x(t) - q0)
    let g = |t: f64, n: usize| -> (f64, f64) {
        let y = s.f(add(q0, sc(u, t)), k * n);
        let d = sub(y, q0);
        (dot(l, d), norm(d))
    };
    let t0 = 2e-5;
    let mut found: Vec<(f64, usize)> = Vec::new();
    for &sg in &[1.0, -1.0] {
        let npts = 6000;
        for n in 5..11 {
            let mut prev: Option<(f64, f64, f64)> = None;
            for i in 0..=npts {
                let t = sg * t0 * lam.abs().powf(i as f64 / npts as f64);
                let (gv, dist) = g(t, n);
                if let Some((tp, gp, dp)) = prev {
                    if gp * gv < 0.0 && dist < 0.01 && dp < 0.01 {
                        // staged bisection
                        let (mut lo, mut hi, mut glo) = (tp, t, gp);
                        let mut good = true;
                        let nst = 10;
                        for stage in 0..nst {
                            let nn = n + stage;
                            // widen the bracket until it straddles the zero of g_nn
                            let mut w = hi - lo;
                            let mut straddle = false;
                            for _ in 0..40 {
                                if g(lo, nn).0 * g(hi, nn).0 < 0.0 {
                                    straddle = true;
                                    break;
                                }
                                lo -= w;
                                hi += w;
                                w *= 2.0;
                            }
                            if !straddle {
                                good = stage > 2;
                                break;
                            }
                            glo = g(lo, nn).0;
                            for _ in 0..(if stage + 1 == nst { 60 } else { 12 }) {
                                let mid = 0.5 * (lo + hi);
                                let (gm, _) = g(mid, nn);
                                if gm * glo > 0.0 {
                                    lo = mid;
                                } else {
                                    hi = mid;
                                }
                            }
                        }
                        let _ = glo;
                        if good {
                            let ts = 0.5 * (lo + hi);
                            // first return = smallest n; skip if this t was already found with smaller n
                            if !found.iter().any(|&(tt, _)| ((tt - ts) / ts).abs() < 1e-6) {
                                found.push((ts, n));
                            }
                        }
                    }
                }
                prev = Some((t, gv, dist));
            }
        }
    }
    found.sort_by(|a, b| a.1.cmp(&b.1));
    say!(quiet, "homoclinic candidates (t, first return n): {:?}", found);
    let per: Vec<FBox> = boxes.clone();
    let stable_coords = |x: V, i: usize| -> V { mv(&inv(&per[i].a), sub(x, qs[i])) };
    let mut built = 0;
    for &(ts, _) in found.iter().skip(skip) {
        if built >= nloops {
            break;
        }
        // start: largest shift with |unstable coordinate| <= 0.5 in box units
        let mut z0 = add(q0, sc(u, ts));
        for _ in 0..60 {
            let z = s.f(z0, k);
            if !(stable_coords(z, 0)[0].abs() <= 0.5) {
                break;
            }
            z0 = z;
        }
        // path until back inside box 0 with small coordinates
        let mut zs = vec![z0];
        let mut len = 0;
        for i in 1..=400 {
            zs.push(rmap(zs[i - 1], s.a, s.c));
            if i % k == 0 && i >= 2 * k {
                let y = stable_coords(zs[i], 0);
                if y[0].abs() < 0.05 && y[1].abs() < 0.4 && y[2].abs() < 0.4 {
                    len = i;
                    break;
                }
            }
        }
        if len == 0 && args.iter().any(|s| s == "--debug") {
            for i in (5..=100).step_by(5) {
                eprintln!("   step {}: {:.3?}", i, stable_coords(zs[i], 0));
            }
        }
        if len == 0 {
            say!(quiet, "t = {:e}: no return", ts);
            continue;
        }
        zs.truncate(len + 1);
        // forward exit vectors, backward entry covectors
        let js: Vec<M> = zs.iter().map(|&z| rjac(z, s.a, s.c)).collect();
        let mut d = vec![us[0]];
        for i in 0..len {
            d.push(mv(&js[i], d[i]));
        }
        // derivative of the homoclinic path with respect to the parameters: it starts on the unstable
        // manifold of the periodic point (v_0 = vq_0 + tau' u) and ends on its stable manifold
        let mut vz: Vec<(V, V)> = vec![vq[0]];
        for i in 0..len {
            let (ra, rc) = rpar(zs[i], s.a, s.c);
            let (pa, pc) = vz[i];
            vz.push((add(mv(&js[i], pa), sc(ra, fz)), add(mv(&js[i], pc), sc(rc, fz))));
        }
        let ta = -dot(l, sub(vz[len].0, vq[0].0)) / dot(l, d[len]);
        let tc = -dot(l, sub(vz[len].1, vq[0].1)) / dot(l, d[len]);
        for i in 0..=len {
            vz[i] = (add(vz[i].0, sc(d[i], ta)), add(vz[i].1, sc(d[i], tc)));
        }
        let mut lc = vec![[0.0; 3]; len + 1];
        lc[len] = l;
        for i in (0..len).rev() {
            let w = mv(&tr(&js[i]), lc[i + 1]);
            lc[i] = sc(w, 1.0 / norm(w));
        }
        // entry frame: w1 forward (weak direction), w2 = pulled-back strong direction, then forward
        let proj = |v: V| -> V { sub(v, sc(d[0], dot(lc[0], v) / dot(lc[0], d[0]))) };
        let mut w1 = vec![proj(v1s[0])];
        for i in 0..len {
            w1.push(mv(&js[i], w1[i]));
        }
        let mut back = v2s[0];
        for i in (1..len).rev() {
            let w = mv(&inv(&js[i]), back);
            back = sc(w, 1.0 / norm(w));
        }
        let mut w2 = vec![[0.0; 3], sc(back, norm(v2s[1]))];
        for i in 1..len {
            w2.push(mv(&js[i], w2[i]));
        }
        let tau0 = stable_coords(zs[0], 0)[0].abs();
        // exit size: coefficient on d[i]; anchored at both ends, geometric in between
        let r_first = (1.0 - tau0).min(0.5) * rho_u / 1.1;
        let r_last = cap * rho_u * norm(us[(len - 1) % k]) / norm(d[len - 1]);
        // smallest exit sizes compatible with the last relation: a fixed margin factor, anchored at the end
        let gfix = get("--gamma", 9.0);
        let gam = if r_last * gfix.powf(len as f64 - 2.0) <= r_first { gfix } else { (r_first / r_last).powf(1.0 / (len as f64 - 2.0)) };
        let r_start = r_last * gam.powf(len as f64 - 2.0);
        // entry sizes: at step 1 contain the image of the entry part of box 0; at the end fit in box 0
        let f1 = inv(&cols(d[1], w1[1], w2[1]));
        let c1 = mv(&f1, mv(&js[0], v1s[0]));
        let c2 = mv(&f1, mv(&js[0], v2s[0]));
        let s1a = 1.15 * rho_s * (c1[1].abs() + c2[1].abs());
        let s2a = 1.15 * rho_s * (c1[2].abs() + c2[2].abs());
        let e = inv(&per[0].a);
        let a1 = mv(&e, w1[len]);
        let a2 = mv(&e, w2[len]);
        let off = stable_coords(zs[len], 0);
        let room = (0.85 - off[1].abs()).min(0.85 - off[2].abs());
        let s1b = 0.5 * room / a1[1].abs().max(a1[2].abs());
        let s2b = 0.5 * room / a2[1].abs().max(a2[2].abs());
        let k1 = (s1b / s1a).powf(1.0 / (len as f64 - 2.0));
        let k2 = (s2b / s2a).powf(1.0 / (len as f64 - 2.0));
        say!(quiet, "   length {}: exit margin factor {:.4}, entry margin factors {:.4} {:.4}, end offset {:.3?}", len, gam, k1, k2, off);
        let first = boxes.len();
        let mut ok = gam > 1.02 && k1 > 1.02 && k2 > 1.02;
        let (mut r, mut sz1, mut sz2) = (r_start, s1a, s2a);
        for i in 1..len {
            if args.iter().any(|s| s == "--debug") {
                let j = &js[i];
                let det = j[0][0] * (j[1][1] * j[2][2] - j[1][2] * j[2][1]) - j[0][1] * (j[1][0] * j[2][2] - j[1][2] * j[2][0]) + j[0][2] * (j[1][0] * j[2][1] - j[1][1] * j[2][0]);
                let cs = |a: V, b: V| dot(a, b) / (norm(a) * norm(b));
                eprintln!("   i {} (set {}): |d| {:.2e} |w1| {:.2e} |w2| {:.2e} sizes r {:.2e} s1 {:.2e} s2 {:.2e} cos(d,w1) {:.3} cos(d,w2) {:.3} cos(w1,w2) {:.3} detJ {:.3e}", i, boxes.len(), norm(d[i]), norm(w1[i]), norm(w2[i]), r * norm(d[i]), sz1 * norm(w1[i]), sz2 * norm(w2[i]), cs(d[i], w1[i]), cs(d[i], w2[i]), cs(w1[i], w2[i]), det);
            }
            boxes.push(FBox { x: zs[i], a: cols(sc(d[i], r), sc(w1[i], sz1), sc(w2[i], sz2)), va: vz[i].0, vc: vz[i].1 });
            let idx = boxes.len() - 1;
            edges.push((if i == 1 { 0 } else { idx - 1 }, idx));
            r /= gam;
            sz1 *= k1;
            // strong entry direction: keep the actual size close to that of the weak one, within what the
            // first and last relations allow (growth factor at least kk per step, final size at most s2b)
            if i + 1 < len {
                let kk = k2.min(1.15);
                let target = sz1 * norm(w1[i + 1]) / norm(w2[i + 1]);
                let capz = s2b / kk.powf((len - 2 - i) as f64);
                sz2 = (kk * sz2).max(target).min(capz).max(kk * sz2);
            }
        }
        edges.push((boxes.len() - 1, 0));
        loops.push((first, boxes.len()));
        let best = (0.0, first);
        // sampled report
        let mut worst = (f64::INFINITY, f64::INFINITY);
        for &(i, j) in edges.iter().filter(|e| e.0 >= first || e.1 >= first) {
            let (a, b) = sample_edge(&s, &boxes[i], &boxes[j]);
            if a < 0.0 || b < 0.0 {
                ok = false;
                say!(quiet, "   sampled edge {} -> {} fails: entry margin {:.4}, face margin {:.4}", i, j, a, b);
            }
            worst = (worst.0.min(a), worst.1.min(b));
        }
        say!(quiet, "loop t = {:e}: length {}, sampled margins {:.4} {:.4}, marker distance {:.4}, {}", ts, len, worst.0, worst.1, best.0, if ok { "ok" } else { "FAILS" });
        built += 1;
    }
    // markers: in each loop, the set farthest from all the sets outside the loop
    for &(lo, hi) in &loops {
        let mut best = (0.0, lo);
        for i in lo..hi {
            let mut dm = f64::INFINITY;
            for j in (0..boxes.len()).filter(|&j| j < lo || j >= hi) {
                dm = dm.min(norm(sub(boxes[i].x, boxes[j].x)));
            }
            if dm > best.0 {
                best = (dm, i);
            }
        }
        say!(quiet, "marker {} at distance {:.4} from the other sets", best.1, best.0);
        markers.push(best.1);
    }
    for i in 0..k {
        let (a, b) = sample_edge(&s, &boxes[i], &boxes[(i + 1) % k]);
        say!(quiet, "cycle edge {}: sampled margins {:.4} {:.4}", i, a, b);
    }
    let fixr = |n: i128, d: i128, h: f64| -> (i128, i128) {
        let lo = (n * ONE).div_euclid(d);
        let hi = -((-n * ONE).div_euclid(d));
        (lo - tofix(h), hi + tofix(h))
    };
    let (alo, ahi) = match fixbox {
        Some(b) => b,
        None => fixr(an, ad, half),
    };
    let (clo, chi) = match cbox {
        Some(b) => b,
        None => fixr(cn, cd, get("--c-half", half)),
    };
    // relations for R^steps: keep set 0 and every steps-th set of the loop
    let steps = get("--steps", 5.0) as usize;
    let (boxes, edges, markers, kper) = if steps > 1 {
        assert!(steps == k && loops.len() <= 1);
        let mut b2 = vec![boxes[0].clone()];
        let mut e2 = vec![(0usize, 0usize)];
        let mut m2 = Vec::new();
        if let Some(&(lo, hi)) = loops.first() {
            // path index i = 1..len-1 is boxes[lo + i - 1]
            let len = hi - lo + 1;
            let mut best = (0.0, 0usize);
            for i in (steps..len).step_by(steps) {
                b2.push(boxes[lo + i - 1].clone());
                let idx = b2.len() - 1;
                e2.push((idx - 1, idx));
                let dm = norm(sub(b2[idx].x, b2[0].x));
                if dm > best.0 {
                    best = (dm, idx);
                }
            }
            e2.push((b2.len() - 1, 0));
            m2.push(best.1);
        }
        (b2, e2, m2, 1usize)
    } else {
        (boxes, edges, markers, k)
    };
    let mut sets: Vec<HSet> = boxes.iter().map(to_hset).collect();
    {
        // cone forms: G_i = I + sum over edges i -> j of S^T G_j S / theta^2, S the stable block of the chart map
        let theta = get("--theta", 0.97);
        let n = boxes.len();
        let sblocks: Vec<[[f64; 2]; 2]> = edges.iter().map(|&(i, j)| {
            let m = mm(&inv(&boxes[j].a), &mm(&s.df(boxes[i].x, steps).1, &boxes[i].a));
            [[m[1][1], m[1][2]], [m[2][1], m[2][2]]]
        }).collect();
        let mut g = vec![[1.0, 0.0, 1.0]; n];
        for _ in 0..2000 {
            let mut gn = vec![[1.0, 0.0, 1.0]; n];
            for (e, &(i, j)) in edges.iter().enumerate() {
                let sb = sblocks[e];
                let gj = [[g[j][0], g[j][1]], [g[j][1], g[j][2]]];
                let mut t = [[0.0; 2]; 2];
                for a in 0..2 {
                    for b in 0..2 {
                        for c in 0..2 {
                            for d in 0..2 {
                                t[a][b] += sb[c][a] * gj[c][d] * sb[d][b];
                            }
                        }
                    }
                }
                gn[i][0] += t[0][0] / (theta * theta);
                gn[i][1] += t[0][1] / (theta * theta);
                gn[i][2] += t[1][1] / (theta * theta);
            }
            let d = (0..n).map(|i| (0..3).map(|c| (gn[i][c] - g[i][c]).abs()).fold(0.0, f64::max)).fold(0.0, f64::max);
            g = gn;
            if d < 1e-9 {
                break;
            }
        }
        for i in 0..n {
            for c in 0..3 {
                sets[i].g[c] = tofix(g[i][c].min(1e6).max(-1e6));
            }
        }
    }
    let w = Witness { alo, ahi, clo, chi, period: kper, steps, sets, edges, markers };
    write_witness(&w, out);
    say!(quiet, "wrote {} ({} sets)", out, w.sets.len());
}
