// Standalone checker for the trapping region of gradient descent on two-example quadratic regression.
//
// Model. Unit inputs x1, x2 with <x1,x2> = c, labels y = (1, 3/2), step alpha. For U in R^{m x d} put
//   s1 = |U x1|^2, s2 = |U x2|^2, b = <U x1, U x2>          (Gram coordinates, s1 s2 >= b^2).
// One step of gradient descent on L = (1/4) sum_i (|U x_i|^2 - y_i)^2 acts on (s1, s2, b) by the
// polynomial map R below (e_i = s_i - y_i):
//   U x1 -> p U x1 + q U x2,   U x2 -> r U x1 + t U x2,
//   p = 1 - alpha e1, q = -alpha c e2, r = -alpha c e1, t = 1 - alpha e2.
//
// Claim checked. A finite union D of closed grid cells (side 1/32) is given by a witness file. For every
// (alpha, c) in the parameter box and every positive semidefinite point S of a cell of D, R(S) lies in a
// cell of D. All arithmetic is integer arithmetic: numbers are integers times 2^-40 and every product is
// rounded outward, so each computed interval contains the exact real range. No floating point is used
// in any decision.
//
// Commands:
//   tile <alo> <ahi> <clo> <chi> <dir> <rectangle.json>   build witnesses by bisection of the parameter
//                                                         box (search; not part of the proof)
//   verify-all <dir> <alo> <ahi> <clo> <chi> <rectangle.json>
//        the proof: every witness of <dir> is checked (forward invariance, horseshoe charts of the
//        rectangle certificate inside the region), and the witness boxes must cover the parameter box
//   verify <witness> [rectangle.json]                     check one witness
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use std::io::{BufRead, Write};

const SH: u32 = 40;
const ONE: i128 = 1i128 << SH;
const HB: u32 = 5; // cell side 2^-5
const H: i128 = ONE >> HB;
const N1: usize = 112; // s1 in [0, 3.5]
const N2: usize = 128; // s2 in [0, 4]
const NB: usize = 120; // b in [-3.75, 3.75]
const NK: usize = 2 * NB;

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
    fn meet(self, o: Iv) -> Iv {
        Iv::new(self.lo.max(o.lo), self.hi.min(o.hi))
    }
    fn hull(self, o: Iv) -> Iv {
        Iv { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }
    fn sym(d: i128) -> Iv {
        Iv { lo: -d, hi: d }
    }
}
// smallest fixed-point x >= 0 with x^2 >= s1*s2 (x, s1, s2 scaled by 2^40)
fn sqrt_up_prod(s1: i128, s2: i128) -> i128 {
    if s1 <= 0 || s2 <= 0 {
        return 0;
    }
    let n = (s1 as u128) * (s2 as u128); // = x^2 target, scaled by 2^80
    let mut x = (n as f64).sqrt() as u128;
    while x * x < n {
        x += 1;
    }
    while x > 0 && (x - 1) * (x - 1) >= n {
        x -= 1;
    }
    x as i128
}

#[derive(Clone, Copy)]
struct Par {
    a: Iv,
    c: Iv,
}

// natural interval extension of R
fn map_nat(s1: Iv, s2: Iv, b: Iv, par: Par) -> [Iv; 3] {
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
fn jac(s1: Iv, s2: Iv, b: Iv, par: Par) -> [[Iv; 3]; 3] {
    let e1 = s1.sub(Iv::int(1));
    let e2 = s2.sub(Iv::pt(3 * ONE / 2));
    let a = par.a;
    let ac = par.a.mul(par.c);
    let p = Iv::int(1).sub(a.mul(e1));
    let q = ac.mul(e2).neg();
    let r = ac.mul(e1).neg();
    let t = Iv::int(1).sub(a.mul(e2));
    let ps1qb = p.mul(s1).add(q.mul(b)); // <v1', v1>
    let pbqs2 = p.mul(b).add(q.mul(s2)); // <v1', v2>
    let rs1tb = r.mul(s1).add(t.mul(b)); // <v2', v1>
    let rbts2 = r.mul(b).add(t.mul(s2)); // <v2', v2>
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
// enclosure of R(box) : meet of the natural extension and the mean value form
fn enclose(s1: Iv, s2: Iv, b: Iv, par: Par) -> [Iv; 3] {
    let nat = map_nat(s1, s2, b, par);
    let m = [(s1.lo + s1.hi) >> 1, (s2.lo + s2.hi) >> 1, (b.lo + b.hi) >> 1];
    let d = [
        Iv::new(s1.lo - m[0], s1.hi - m[0]),
        Iv::new(s2.lo - m[1], s2.hi - m[1]),
        Iv::new(b.lo - m[2], b.hi - m[2]),
    ];
    let c = map_nat(Iv::pt(m[0]), Iv::pt(m[1]), Iv::pt(m[2]), par);
    let j = jac(s1, s2, b, par);
    let mut out = [Iv::pt(0); 3];
    for i in 0..3 {
        let mv = c[i].add(j[i][0].mul(d[0])).add(j[i][1].mul(d[1])).add(j[i][2].mul(d[2]));
        out[i] = nat[i].meet(mv);
    }
    out
}

fn idx(i: usize, j: usize, k: usize) -> usize {
    (i * N2 + j) * NK + k
}
// cell bounds
fn cell(i: usize, j: usize, k: usize) -> (Iv, Iv, Iv) {
    (
        Iv::new(i as i128 * H, (i as i128 + 1) * H),
        Iv::new(j as i128 * H, (j as i128 + 1) * H),
        Iv::new((k as i128 - NB as i128) * H, (k as i128 + 1 - NB as i128) * H),
    )
}
// does the closed cell contain a positive semidefinite point?
fn in_cone(i: usize, j: usize, k: usize) -> bool {
    let (s1, s2, b) = cell(i, j, k);
    let m = if b.lo > 0 {
        b.lo
    } else if b.hi < 0 {
        -b.hi
    } else {
        0
    };
    m * m <= s1.hi * s2.hi
}
// Index boxes (inclusive) of the cells that can contain a PSD point of the image of the PSD part of a
// cell: one box for each of the sub^3 sub-boxes of the cell. None if the image may leave the domain.
fn target(i: usize, j: usize, k: usize, par: Par, sub: i128) -> Option<Vec<[u16; 6]>> {
    let (s1, s2, b0) = cell(i, j, k);
    let bm = sqrt_up_prod(s1.hi, s2.hi);
    let b = Iv::new(b0.lo.max(-bm), b0.hi.min(bm));
    let mut out = Vec::with_capacity((sub * sub * sub) as usize);
    let lim1 = N1 as i128 * H;
    let lim2 = N2 as i128 * H;
    let limb = NB as i128 * H;
    let f = |x: i128| (x >> (SH - HB)) as u16; // floor(x / H), x >= 0
    for u in 0..sub {
        for v in 0..sub {
            for w in 0..sub {
                let part = |x: Iv, n: i128| {
                    let wd = x.hi - x.lo;
                    Iv::new(x.lo + wd * n / sub, x.lo + wd * (n + 1) / sub)
                };
                let (t1, t2, tb) = (part(s1, u), part(s2, v), part(b, w));
                // skip sub-boxes without PSD points
                let mb = if tb.lo > 0 {
                    tb.lo
                } else if tb.hi < 0 {
                    -tb.hi
                } else {
                    0
                };
                if mb * mb > t1.hi * t2.hi {
                    continue;
                }
                let e = enclose(t1, t2, tb, par);
                // the image of a PSD point is PSD: clip with the cone
                if e[0].hi < 0 || e[1].hi < 0 {
                    continue; // no PSD point in this enclosure, hence no PSD point in the sub-box
                }
                let s1n = Iv { lo: e[0].lo.max(0), hi: e[0].hi };
                let s2n = Iv { lo: e[1].lo.max(0), hi: e[1].hi };
                let bmn = sqrt_up_prod(s1n.hi, s2n.hi);
                let bn = Iv { lo: e[2].lo.max(-bmn), hi: e[2].hi.min(bmn) };
                if bn.lo > bn.hi {
                    continue;
                }
                if s1n.hi >= lim1 || s2n.hi >= lim2 || bn.lo < -limb || bn.hi >= limb {
                    return None;
                }
                out.push([f(s1n.lo), f(s1n.hi), f(s2n.lo), f(s2n.hi), f(bn.lo + limb), f(bn.hi + limb)]);
            }
        }
    }
    Some(out)
}

struct Sat {
    s: Vec<u32>,
}
impl Sat {
    // summed-area table of bad cells (in cone and not alive)
    fn build(cone: &[bool], alive: &[bool]) -> Sat {
        let (a, b, c) = (N1 + 1, N2 + 1, NK + 1);
        let mut s = vec![0u32; a * b * c];
        let at = |i: usize, j: usize, k: usize| (i * b + j) * c + k;
        for i in 0..N1 {
            for j in 0..N2 {
                for k in 0..NK {
                    let x = (cone[idx(i, j, k)] && !alive[idx(i, j, k)]) as u32;
                    let v = x + s[at(i, j + 1, k + 1)] + s[at(i + 1, j, k + 1)] + s[at(i + 1, j + 1, k)] + s[at(i, j, k)];
                    let w = s[at(i, j, k + 1)] + s[at(i, j + 1, k)] + s[at(i + 1, j, k)];
                    s[at(i + 1, j + 1, k + 1)] = v - w;
                }
            }
        }
        Sat { s }
    }
    fn count(&self, t: &[u16; 6]) -> u32 {
        let (b, c) = (N2 + 1, NK + 1);
        let at = |i: usize, j: usize, k: usize| (i * b + j) * c + k;
        let (i0, i1, j0, j1, k0, k1) = (t[0] as usize, t[1] as usize + 1, t[2] as usize, t[3] as usize + 1, t[4] as usize, t[5] as usize + 1);
        let s = &self.s;
        (s[at(i1, j1, k1)] + s[at(i0, j0, k1)] + s[at(i0, j1, k0)] + s[at(i1, j0, k0)])
            - (s[at(i0, j1, k1)] + s[at(i1, j0, k1)] + s[at(i1, j1, k0)] + s[at(i0, j0, k0)])
    }
}

fn parse_q(s: &str) -> BigRational {
    if let Some((a, b)) = s.split_once('/') {
        BigRational::new(a.parse().unwrap(), b.parse().unwrap())
    } else {
        BigRational::from_integer(s.parse().unwrap())
    }
}
fn q_floor_fx(x: &BigRational) -> i128 {
    (x * BigRational::from_integer(BigInt::from(ONE))).floor().to_integer().to_i128().unwrap()
}
fn q_ceil_fx(x: &BigRational) -> i128 {
    (x * BigRational::from_integer(BigInt::from(ONE))).ceil().to_integer().to_i128().unwrap()
}
fn par_from(alo: &str, ahi: &str, clo: &str, chi: &str) -> Par {
    Par {
        a: Iv::new(q_floor_fx(&parse_q(alo)), q_ceil_fx(&parse_q(ahi))),
        c: Iv::new(q_floor_fx(&parse_q(clo)), q_ceil_fx(&parse_q(chi))),
    }
}

fn cone_table() -> Vec<bool> {
    let mut cone = vec![false; N1 * N2 * NK];
    for i in 0..N1 {
        for j in 0..N2 {
            for k in 0..NK {
                cone[idx(i, j, k)] = in_cone(i, j, k);
            }
        }
    }
    cone
}

fn write_witness(path: &str, hdr: &[String; 4], sub: i128, alive: &[bool]) {
    let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
    writeln!(f, "gd-trap-witness 1").unwrap();
    writeln!(f, "grid {} {} {} side 1/{}", N1, N2, NK, 1 << HB).unwrap();
    writeln!(f, "params {} {} {} {}", hdr[0], hdr[1], hdr[2], hdr[3]).unwrap();
    writeln!(f, "sub {}", sub).unwrap();
    // run-length encoding along k for each column (i, j)
    for i in 0..N1 {
        for j in 0..N2 {
            let mut runs = vec![];
            let mut k = 0;
            while k < NK {
                if alive[idx(i, j, k)] {
                    let s = k;
                    while k < NK && alive[idx(i, j, k)] {
                        k += 1;
                    }
                    runs.push(format!("{}-{}", s, k - 1));
                } else {
                    k += 1;
                }
            }
            if !runs.is_empty() {
                writeln!(f, "{} {} {}", i, j, runs.join(" ")).unwrap();
            }
        }
    }
}
fn read_witness(path: &str) -> ([String; 4], i128, Vec<bool>) {
    let f = std::io::BufReader::new(std::fs::File::open(path).unwrap());
    let mut lines = f.lines().map(|l| l.unwrap());
    assert_eq!(lines.next().unwrap(), "gd-trap-witness 1");
    assert_eq!(lines.next().unwrap(), format!("grid {} {} {} side 1/{}", N1, N2, NK, 1 << HB));
    let pl = lines.next().unwrap();
    let pv: Vec<&str> = pl.split_whitespace().collect();
    assert_eq!(pv[0], "params");
    let hdr = [pv[1].to_string(), pv[2].to_string(), pv[3].to_string(), pv[4].to_string()];
    let sl = lines.next().unwrap();
    let sub: i128 = sl.strip_prefix("sub ").unwrap().parse().unwrap();
    assert!((1..=8).contains(&sub));
    let mut alive = vec![false; N1 * N2 * NK];
    for l in lines {
        let v: Vec<&str> = l.split_whitespace().collect();
        let (i, j): (usize, usize) = (v[0].parse().unwrap(), v[1].parse().unwrap());
        assert!(i < N1 && j < N2);
        for r in &v[2..] {
            let (a, b) = r.split_once('-').unwrap();
            let (a, b): (usize, usize) = (a.parse().unwrap(), b.parse().unwrap());
            assert!(a <= b && b < NK);
            for k in a..=b {
                alive[idx(i, j, k)] = true;
            }
        }
    }
    (hdr, sub, alive)
}

fn search_box(hdr: &[String; 4], sub: i128, cone: &[bool]) -> (usize, Vec<bool>) {
    let par = par_from(&hdr[0], &hdr[1], &hdr[2], &hdr[3]);
    let mut alive = cone.to_vec();
    let mut tg: Vec<[u16; 6]> = Vec::new();
    let mut off: Vec<(u32, u32)> = vec![(0, 0); N1 * N2 * NK];
    for i in 0..N1 {
        for j in 0..N2 {
            for k in 0..NK {
                if cone[idx(i, j, k)] {
                    match target(i, j, k, par, sub) {
                        Some(v) => {
                            off[idx(i, j, k)] = (tg.len() as u32, v.len() as u32);
                            tg.extend(v);
                        }
                        None => alive[idx(i, j, k)] = false,
                    }
                }
            }
        }
    }
    loop {
        let sat = Sat::build(cone, &alive);
        let mut removed = 0usize;
        for x in 0..alive.len() {
            if alive[x] {
                let (o, l) = off[x];
                if tg[o as usize..(o + l) as usize].iter().any(|t| sat.count(t) > 0) {
                    alive[x] = false;
                    removed += 1;
                }
            }
        }
        if removed == 0 {
            break;
        }
    }
    (alive.iter().filter(|&&x| x).count(), alive)
}

fn qs(x: &BigRational) -> String {
    if x.is_integer() {
        format!("{}", x.numer())
    } else {
        format!("{}/{}", x.numer(), x.denom())
    }
}

// bisection of the parameter box until the largest invariant union of cells contains the horseshoe charts
fn tile(args: &[String]) {
    let (dir, rj) = (&args[4], &args[5]);
    let sub: i128 = args.get(6).map(|s| s.parse().unwrap()).unwrap_or(1);
    let maxdepth: usize = args.get(7).map(|s| s.parse().unwrap()).unwrap_or(8);
    std::fs::create_dir_all(dir).unwrap();
    let cone = cone_table();
    let mut stack = vec![([parse_q(&args[0]), parse_q(&args[1]), parse_q(&args[2]), parse_q(&args[3])], 0usize)];
    let mut n = 0usize;
    let mut manifest = String::new();
    while let Some((bx, depth)) = stack.pop() {
        let hdr = [qs(&bx[0]), qs(&bx[1]), qs(&bx[2]), qs(&bx[3])];
        let (cnt, alive) = search_box(&hdr, sub, &cone);
        // the horseshoe charts exist only for alpha >= 1 (rectangle certificate)
        let good = cnt > 0 && (bx[0] < BigRational::from_integer(1.into()) || charts_inside(rj, &hdr, &cone, &alive, false));
        eprintln!("depth {} box [{}, {}] x [{}, {}]: {} cells, {}", depth, hdr[0], hdr[1], hdr[2], hdr[3], cnt, if good { "kept" } else { "split" });
        if good {
            let name = format!("w{:03}.txt", n);
            write_witness(&format!("{}/{}", dir, name), &hdr, sub, &alive);
            manifest.push_str(&name);
            manifest.push('\n');
            n += 1;
        } else {
            assert!(depth < maxdepth, "maximal depth reached");
            let two = BigRational::from_integer(2.into());
            // split the side that is longer relative to the initial box
            let wa = (&bx[1] - &bx[0]) / (parse_q(&args[1]) - parse_q(&args[0]));
            let wc = (&bx[3] - &bx[2]) / (parse_q(&args[3]) - parse_q(&args[2]));
            if wa >= wc {
                let m = (&bx[0] + &bx[1]) / &two;
                stack.push(([m.clone(), bx[1].clone(), bx[2].clone(), bx[3].clone()], depth + 1));
                stack.push(([bx[0].clone(), m, bx[2].clone(), bx[3].clone()], depth + 1));
            } else {
                let m = (&bx[2] + &bx[3]) / &two;
                stack.push(([bx[0].clone(), bx[1].clone(), m.clone(), bx[3].clone()], depth + 1));
                stack.push(([bx[0].clone(), bx[1].clone(), bx[2].clone(), m], depth + 1));
            }
        }
    }
    std::fs::write(format!("{}/MANIFEST", dir), manifest).unwrap();
    eprintln!("{} witnesses", n);
}

struct Report {
    ok: bool,
    cells: usize,
    inner: usize,
    full: Vec<bool>,
    hdr: [String; 4],
}
fn verify_one(path: &str, rj: Option<&str>, cone: &[bool], verbose: bool) -> Report {
    let (hdr, sub, alive) = read_witness(path);
    let par = par_from(&hdr[0], &hdr[1], &hdr[2], &hdr[3]);
    let mut ok = true;
    let mut cnt = 0usize;
    for x in 0..alive.len() {
        if alive[x] {
            cnt += 1;
            if !cone[x] {
                ok = false;
            }
        }
    }
    ok &= cnt > 0;
    let sat = Sat::build(cone, &alive);
    let (mut bad, mut maxw) = (0usize, [0usize; 3]);
    for i in 0..N1 {
        for j in 0..N2 {
            for k in 0..NK {
                if !alive[idx(i, j, k)] {
                    continue;
                }
                match target(i, j, k, par, sub) {
                    Some(v) => {
                        if v.iter().any(|t| sat.count(t) > 0) {
                            bad += 1;
                        }
                        for t in &v {
                            maxw[0] = maxw[0].max((t[1] - t[0] + 1) as usize);
                            maxw[1] = maxw[1].max((t[3] - t[2] + 1) as usize);
                            maxw[2] = maxw[2].max((t[5] - t[4] + 1) as usize);
                        }
                    }
                    None => bad += 1,
                }
            }
        }
    }
    ok &= bad == 0;
    // full columns: every PSD matrix with (s1, s2) in the column cell belongs to D
    let mut full = vec![false; N1 * N2];
    for i in 0..N1 {
        for j in 0..N2 {
            full[i * N2 + j] = (0..NK).all(|k| !cone[idx(i, j, k)] || alive[idx(i, j, k)]);
        }
    }
    // cells strictly inside the cone: lower bound for the volume of D
    let mut inner = 0usize;
    for i in 1..N1 {
        for j in 1..N2 {
            for k in 0..NK {
                if alive[idx(i, j, k)] {
                    let (s1, s2, b) = cell(i, j, k);
                    let m = b.lo.abs().max(b.hi.abs());
                    if m * m < s1.lo * s2.lo {
                        inner += 1;
                    }
                }
            }
        }
    }
    // the horseshoe charts exist only for parameter boxes inside the rectangle certificate (alpha >= 1)
    let mut chart_ok = true;
    let with_charts = rj.is_some() && parse_q(&hdr[0]) >= BigRational::from_integer(1.into());
    if with_charts {
        chart_ok = charts_inside(rj.unwrap(), &hdr, cone, &alive, verbose);
    }
    ok &= chart_ok;
    println!(
        "{}: alpha in [{}, {}], c in [{}, {}]: {} cells ({} strictly inside the cone), invariance failures {}, largest image box {}x{}x{} cells, charts inside: {} -> {}",
        path.rsplit('/').next().unwrap(), hdr[0], hdr[1], hdr[2], hdr[3], cnt, inner, bad, maxw[0], maxw[1], maxw[2], if with_charts { if chart_ok { "true" } else { "false" } } else { "not applicable" }, if ok { "ok" } else { "FAIL" }
    );
    Report { ok, cells: cnt, inner, full, hdr }
}
fn largest_full(full: &[bool]) -> (usize, usize) {
    let mut best = (0usize, 0usize, 0usize);
    for a in 1..=N1 {
        let mut b = N2;
        for i in 0..a {
            let mut bj = 0;
            while bj < N2 && full[i * N2 + bj] {
                bj += 1;
            }
            b = b.min(bj);
        }
        if a * b > best.0 {
            best = (a * b, a, b);
        }
    }
    (best.1, best.2)
}
fn header() {
    println!("model: unit inputs, labels (1, 3/2); Gram coordinates s1 = |U x1|^2, s2 = |U x2|^2, b = <U x1, U x2>");
    println!("grid: s1 in [0, {}/32], s2 in [0, {}/32], b in [-{}/32, {}/32], cell side 1/{}; arithmetic: integers times 2^-{}, outward rounding", N1, N2, NB, NB, 1 << HB, SH);
}
fn verify(args: &[String]) -> bool {
    header();
    let cone = cone_table();
    let r = verify_one(&args[0], args.get(1).map(|s| s.as_str()), &cone, true);
    let (a, b) = largest_full(&r.full);
    println!("every PSD Gram matrix with s1 <= {}/32 and s2 <= {}/32 lies in D", a, b);
    println!("{}", if r.ok { "PASS" } else { "FAIL" });
    r.ok
}
fn covers(rects: &[[BigRational; 4]], bx: &[BigRational; 4]) -> bool {
    let (alo, ahi, clo, chi) = (&bx[0], &bx[1], &bx[2], &bx[3]);
    let mut xs: Vec<BigRational> = vec![alo.clone(), ahi.clone()];
    for r in rects {
        for x in [&r[0], &r[1]] {
            if x > alo && x < ahi {
                xs.push(x.clone());
            }
        }
    }
    xs.sort();
    xs.dedup();
    let strips: Vec<(BigRational, BigRational)> = if xs.len() == 1 { vec![(xs[0].clone(), xs[0].clone())] } else { xs.windows(2).map(|w| (w[0].clone(), w[1].clone())).collect() };
    for (x0, x1) in strips {
        let mut iv: Vec<(BigRational, BigRational)> = rects.iter().filter(|r| r[0] <= x0 && r[1] >= x1).map(|r| (r[2].clone(), r[3].clone())).collect();
        iv.sort();
        let mut reach: Option<BigRational> = None;
        for (l, h) in iv {
            match &reach {
                None => {
                    if &l <= clo {
                        reach = Some(h);
                    }
                }
                Some(r) => {
                    if &l <= r && &h > r {
                        reach = Some(h);
                    }
                }
            }
        }
        match reach {
            Some(r) if &r >= chi => {}
            _ => return false,
        }
    }
    true
}
fn verify_all(args: &[String]) -> bool {
    header();
    let dir = &args[0];
    let bx = [parse_q(&args[1]), parse_q(&args[2]), parse_q(&args[3]), parse_q(&args[4])];
    let rj = args.get(5).map(|s| s.as_str());
    let cone = cone_table();
    let manifest = std::fs::read_to_string(format!("{}/MANIFEST", dir)).unwrap();
    let mut ok = true;
    let mut rects = vec![];
    let mut full = vec![true; N1 * N2];
    let (mut n, mut minc, mut mini) = (0usize, usize::MAX, usize::MAX);
    for name in manifest.lines() {
        let r = verify_one(&format!("{}/{}", dir, name), rj, &cone, false);
        ok &= r.ok;
        n += 1;
        minc = minc.min(r.cells);
        mini = mini.min(r.inner);
        for (f, g) in full.iter_mut().zip(r.full.iter()) {
            *f &= *g;
        }
        rects.push([parse_q(&r.hdr[0]), parse_q(&r.hdr[1]), parse_q(&r.hdr[2]), parse_q(&r.hdr[3])]);
    }
    let cov = covers(&rects, &bx);
    ok &= cov && n > 0;
    println!("{} witnesses; their parameter boxes cover [{}, {}] x [{}, {}]: {}", n, args[1], args[2], args[3], args[4], cov);
    println!("smallest region: {} cells, {} strictly inside the cone (volume at least {}/32768)", minc, mini, mini);
    let (a, b) = largest_full(&full);
    println!("common to all witnesses: every PSD Gram matrix with s1 <= {}/32 and s2 <= {}/32 lies in D", a, b);
    println!("{}", if ok { "PASS" } else { "FAIL" });
    ok
}

// The horseshoe charts of the rectangle certificate are parallelograms in the plane p = (p1, p2) of
// rank-one weights (Gram point (p1^2, p2^2, p1 p2)). Check that they lie in D for all leaves meeting
// the parameter box.
fn charts_inside(path: &str, hdr: &[String; 4], cone: &[bool], alive: &[bool], verbose: bool) -> bool {
    let v: serde_json::Value = serde_json::from_reader(std::fs::File::open(path).unwrap()).unwrap();
    let rd = |x: &serde_json::Value| parse_q(x.as_str().unwrap());
    let (alo, ahi, clo, chi) = (parse_q(&hdr[0]), parse_q(&hdr[1]), parse_q(&hdr[2]), parse_q(&hdr[3]));
    let (mut leaves, mut charts, mut fails) = (0, 0, 0);
    let mut cover: Vec<[BigRational; 4]> = vec![];
    let mut ext = [0i128, 0, i128::MAX, 0]; // max |p1|, max |p2|, min |p2|
    for leaf in v.as_array().unwrap() {
        let p = &leaf["family"]["params"];
        let (la, ha, lc, hc) = (rd(&p[0][0]), rd(&p[0][1]), rd(&p[1][0]), rd(&p[1][1]));
        if ha < alo || la > ahi || hc < clo || lc > chi {
            continue;
        }
        leaves += 1;
        cover.push([la, ha, lc, hc]);
        for ch in leaf["charts"].as_array().unwrap() {
            charts += 1;
            let c: Vec<BigRational> = ch["c"].as_array().unwrap().iter().map(rd).collect();
            let m: Vec<Vec<BigRational>> = ch["m"].as_array().unwrap().iter().map(|r| r.as_array().unwrap().iter().map(rd).collect()).collect();
            // exact bounding box of the state coordinates over the 4-cube
            let mut bx = [Iv::pt(0); 2];
            for (r, b) in bx.iter_mut().enumerate() {
                let rad: BigRational = m[r].iter().map(|x| x.abs()).fold(BigRational::zero(), |a, x| a + x);
                *b = Iv::new(q_floor_fx(&(&c[r] - &rad)), q_ceil_fx(&(&c[r] + &rad)));
            }
            ext[0] = ext[0].max(bx[0].lo.abs()).max(bx[0].hi.abs());
            ext[1] = ext[1].max(bx[1].lo.abs()).max(bx[1].hi.abs());
            ext[2] = ext[2].min(if bx[1].lo > 0 { bx[1].lo } else if bx[1].hi < 0 { -bx[1].hi } else { 0 });
            let ns = 16i128;
            for u in 0..ns {
                for w in 0..ns {
                    let part = |x: Iv, n: i128| {
                        let wd = x.hi - x.lo;
                        Iv::new(x.lo + wd * n / ns, x.lo + wd * (n + 1) / ns)
                    };
                    let (p1, p2) = (part(bx[0], u), part(bx[1], w));
                    let (s1, s2, b) = (p1.sqr(), p2.sqr(), p1.mul(p2));
                    let lim = NB as i128 * H;
                    if s1.hi >= N1 as i128 * H || s2.hi >= N2 as i128 * H || b.lo < -lim || b.hi >= lim {
                        fails += 1;
                        continue;
                    }
                    let f = |x: i128| (x >> (SH - HB)) as usize;
                    for i in f(s1.lo)..=f(s1.hi) {
                        for j in f(s2.lo)..=f(s2.hi) {
                            for k in f(b.lo + lim)..=f(b.hi + lim) {
                                if cone[idx(i, j, k)] && !alive[idx(i, j, k)] {
                                    fails += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // do the selected leaves cover the parameter box?
    let covered = covers(&cover, &[alo.clone(), ahi.clone(), clo.clone(), chi.clone()]);
    let fx = |x: i128| x as f64 / ONE as f64;
    if verbose {
        println!("horseshoe charts: {} leaves meet the parameter box and cover it: {}; {} charts; |p1| <= {:.6}, {:.6} <= |p2| <= {:.6}", leaves, covered, charts, fx(ext[0]), fx(ext[2]), fx(ext[1]));
        println!("horseshoe charts inside D: {} failures", fails);
    }
    fails == 0 && covered && leaves > 0
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("tile") => tile(&args[2..]),
        Some("verify-all") => {
            if !verify_all(&args[2..]) {
                std::process::exit(1);
            }
        }
        Some("verify") => {
            if !verify(&args[2..]) {
                std::process::exit(1);
            }
        }
        _ => {
            eprintln!("usage: tile <alo> <ahi> <clo> <chi> <dir> <rectangle.json> [sub] [maxdepth] | verify-all <dir> <alo> <ahi> <clo> <chi> [rectangle.json] | verify <witness> [rectangle.json]");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fx(x: f64) -> i128 {
        (x * ONE as f64).round() as i128
    }
    // exact rational evaluation of R at a rational point
    use num_traits::One;
    fn exact(s1: &BigRational, s2: &BigRational, b: &BigRational, a: &BigRational, c: &BigRational) -> [BigRational; 3] {
        let one = BigRational::one();
        let e1 = s1 - &one;
        let e2 = s2 - BigRational::new(3.into(), 2.into());
        let p = &one - a * &e1;
        let q = -(a * c * &e2);
        let r = -(a * c * &e1);
        let t = &one - a * &e2;
        let two = BigRational::from_integer(2.into());
        [
            &p * &p * s1 + &two * &p * &q * b + &q * &q * s2,
            &r * &r * s1 + &two * &r * &t * b + &t * &t * s2,
            &p * &r * s1 + (&p * &t + &q * &r) * b + &q * &t * s2,
        ]
    }
    #[test]
    fn enclosure_contains_exact_values() {
        let par = par_from("1", "101/100", "3/10", "33/100");
        let mut seed = 12345u64;
        let mut rnd = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        for _ in 0..2000 {
            let (i, j, k) = (rnd(N1 as u64) as usize, rnd(N2 as u64) as usize, rnd(NK as u64) as usize);
            let (s1, s2, b) = cell(i, j, k);
            let e = enclose(s1, s2, b, par);
            let fr = |lo: i128, u: u64| BigRational::new(BigInt::from(lo) * 16 + BigInt::from(u as i128 * H), BigInt::from(ONE) * 16);
            let x = [fr(s1.lo, rnd(17)), fr(s2.lo, rnd(17)), fr(b.lo, rnd(17))];
            let a = BigRational::new((100 + rnd(2)).into(), 100.into());
            let c = BigRational::new((30 + rnd(4)).into(), 100.into());
            let y = exact(&x[0], &x[1], &x[2], &a, &c);
            for d in 0..3 {
                assert!(q_ceil_fx(&y[d]) >= e[d].lo && q_floor_fx(&y[d]) <= e[d].hi, "cell {i} {j} {k} comp {d}");
            }
        }
    }
    #[test]
    fn sqrt_is_an_upper_bound() {
        for &(a, b) in &[(1.0, 1.5), (0.03125, 3.9), (2.0, 2.0), (1e-6, 1e-6)] {
            let x = sqrt_up_prod(fx(a), fx(b));
            assert!((x as u128) * (x as u128) >= (fx(a) as u128) * (fx(b) as u128));
            assert!(((x - 1) as u128) * ((x - 1) as u128) < (fx(a) as u128) * (fx(b) as u128));
        }
    }
    #[test]
    fn minimiser_is_fixed() {
        // (s1, s2, b) = (1, 3/2, b) is fixed for every b: the enclosure of a thin box contains it
        let par = par_from("1", "1", "1/3", "1/3");
        let e = enclose(Iv::int(1), Iv::pt(3 * ONE / 2), Iv::pt(ONE / 4), par);
        assert!(e[0].lo <= ONE && ONE <= e[0].hi && e[2].lo <= ONE / 4 && ONE / 4 <= e[2].hi);
        assert!(e[0].hi - e[0].lo < 1 << 12);
    }
    #[test]
    fn jacobian_matches_exact_five_point_stencil() {
        // R is cubic in each state variable, so the five-point stencil gives the exact derivative
        let par = par_from("201/200", "201/200", "8/25", "8/25");
        let (a, c) = (parse_q("201/200"), parse_q("8/25"));
        let h = parse_q("1/64");
        for &(x1, x2, xb) in &[("3/4", "5/4", "-1/2"), ("2", "3", "9/4"), ("1/8", "7/2", "1/2")] {
            let x = [parse_q(x1), parse_q(x2), parse_q(xb)];
            let fxp = |q: &BigRational| Iv::new(q_floor_fx(q), q_ceil_fx(q));
            let j = jac(fxp(&x[0]), fxp(&x[1]), fxp(&x[2]), par);
            for v in 0..3 {
                let at = |m: i64| {
                    let mut y = x.clone();
                    y[v] = &y[v] + &h * BigRational::from_integer(m.into());
                    exact(&y[0], &y[1], &y[2], &a, &c)
                };
                let (p1, m1, p2, m2) = (at(1), at(-1), at(2), at(-2));
                for d in 0..3 {
                    let der = (BigRational::from_integer(8.into()) * (&p1[d] - &m1[d]) - (&p2[d] - &m2[d])) / (BigRational::from_integer(12.into()) * &h);
                    assert!(q_ceil_fx(&der) >= j[d][v].lo && q_floor_fx(&der) <= j[d][v].hi, "d{d}/d{v}");
                    assert!(j[d][v].hi - j[d][v].lo < 1 << 16);
                }
            }
        }
    }
    #[test]
    fn corrupted_witness_is_rejected() {
        // a region made of one far cell cannot be invariant
        let cone = cone_table();
        let mut alive = vec![false; N1 * N2 * NK];
        alive[idx(100, 120, NB)] = true;
        let dir = std::env::temp_dir().join("gd-trap-test");
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("bad.txt");
        let hdr = ["1".to_string(), "1".to_string(), "1/3".to_string(), "1/3".to_string()];
        write_witness(path.to_str().unwrap(), &hdr, 1, &alive);
        assert!(!verify_one(path.to_str().unwrap(), None, &cone, false).ok);
    }
}
