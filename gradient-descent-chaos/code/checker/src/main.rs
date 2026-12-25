// Independent audit: all geometry and inequalities use BigRational, with no
// call to dynacert. This checks the single GD witness format below. No search
// for boxes, nonlinear solver or floating decision procedure is required.
// Decimal display is informational. Bit i of a corner selects the upper
// endpoint in order A, B, D, y1, y2. Matrices act on column vectors.
use num_rational::BigRational as Q;
use num_traits::{Signed, ToPrimitive};
use serde_json::{json, Value};
type V = [Q; 2];
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn read(v: &Value) -> Q {
    v.as_str().unwrap().parse().unwrap()
}
struct Chart {
    c: V,
    m: [V; 2],
    l: [V; 2],
}
impl Chart {
    fn new(x: &Value) -> Self {
        assert_eq!(x["u"], 2);
        assert_eq!(x["fibre"], 0);
        let vector = |v: &Value| {
            assert_eq!(v.as_array().unwrap().len(), 2);
            [read(&v[0]), read(&v[1])]
        };
        assert_eq!(x["m"].as_array().unwrap().len(), 2);
        let m = [vector(&x["m"][0]), vector(&x["m"][1])];
        let d = &m[0][0] * &m[1][1] - &m[0][1] * &m[1][0];
        assert_ne!(d, q(0));
        let l = [
            [&m[1][1] / &d, -&m[0][1] / &d],
            [-&m[1][0] / &d, &m[0][0] / &d],
        ];
        Self {
            c: vector(&x["c"]),
            m,
            l,
        }
    }
    fn face(&self, i: usize, s: i64, t: i64) -> V {
        std::array::from_fn(|j| &self.c[j] + &self.m[j][i] * q(s) + &self.m[j][1 - i] * q(t))
    }
    fn coord(&self, i: usize, p: &V) -> Q {
        &self.l[i][0] * (&p[0] - &self.c[0]) + &self.l[i][1] * (&p[1] - &self.c[1])
    }
}
// A face normal separates iff all opposite vertices are strictly beyond it.
fn sep(a: &Chart, b: &Chart) -> Q {
    let mut best = q(-1);
    for (x, y) in [(a, b), (b, a)] {
        for i in 0..2 {
            for s in [-1, 1] {
                let mut worst = None;
                for u in [-1, 1] {
                    for v in [-1, 1] {
                        let w = q(s) * x.coord(i, &y.face(0, u, v)) - q(1);
                        worst = Some(worst.map_or(w.clone(), |a: Q| a.min(w)));
                    }
                }
                best = best.max(worst.unwrap());
            }
        }
    }
    best
}
// Bernstein ordinates of p and p^3 - y p, p linear from x to z.
fn coeff(x: &Q, z: &Q, k: usize, y: &Q) -> (Q, Q) {
    let p = (x * q(3 - k as i64) + z * q(k as i64)) / q(3);
    let cube = match k {
        0 => x * x * x,
        1 => x * x * z,
        2 => x * z * z,
        _ => z * z * z,
    };
    let r = cube - y * &p;
    (p, r)
}
fn run(v: &Value, r: &Q, verbose: bool) -> bool {
    let center = [
        q(19) / q(20),
        q(19) / q(20),
        q(19) / q(60),
        q(1),
        q(3) / q(2),
    ];
    assert!(*r > q(0) && &center[0] - r > &center[2] + r && &center[2] > r);
    let charts: Vec<_> = v["charts"]
        .as_array()
        .unwrap()
        .iter()
        .map(Chart::new)
        .collect();
    assert_eq!(charts.len(), 9);
    let mut gap = None;
    for i in 0..9 {
        for j in 0..i {
            let g = sep(&charts[i], &charts[j]);
            if g <= q(0) {
                eprintln!("overlap or no separator {i} {j}");
                return false;
            }
            gap = Some(gap.map_or(g.clone(), |a: Q| a.min(g)));
        }
    }
    let g = gap.unwrap();
    if verbose {
        println!("36 separators: min {g} ~ {:.12}", g.to_f64().unwrap());
    }
    let mut minimum = None;
    let mut place = String::new();
    for (a, b) in [
        (0, 0),
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
        (5, 6),
        (6, 7),
        (7, 8),
        (8, 0),
    ] {
        for i in 0..2 {
            let mut orientation = 0;
            for s in [-1, 1] {
                let x = charts[a].face(i, s, -1);
                let z = charts[a].face(i, s, 1);
                for k in 0..4 {
                    for mask in 0..32 {
                        let [aa, bb, d, y1, y2]: [Q; 5] = std::array::from_fn(|j| {
                            if mask & (1 << j) == 0 {
                                &center[j] - r
                            } else {
                                &center[j] + r
                            }
                        });
                        let (p, u) = coeff(&x[0], &z[0], k, &y1);
                        let (t, w) = coeff(&x[1], &z[1], k, &y2);
                        let image = [p - aa * &u - &d * &w, t - d * u - bb * w];
                        let h = charts[b].coord(i, &image) * q(s);
                        if orientation == 0 {
                            orientation = if h > q(0) { 1 } else { -1 };
                        }
                        let m = h * q(orientation) - q(1);
                        if m <= q(0) {
                            eprintln!("FAIL radius {r} edge {a}->{b} axis {i} face {s} k={k} mask={mask} margin={m}");
                            return false;
                        }
                        if minimum.as_ref().is_none_or(|old| &m < old) {
                            place = format!("{a}->{b} axis {i} face {s} k={k} mask={mask}");
                            minimum = Some(m);
                        }
                    }
                }
            }
            if verbose {
                println!("{a}->{b} axis {i} orientation {orientation}");
            }
        }
    }
    let m = minimum.unwrap();
    println!(
        "PASS radius {r}, 5120 coefficients, minimum {m} ~ {:.15}, {place}",
        m.to_f64().unwrap()
    );
    true
}
fn validate(v: &Value) -> Q {
    assert_eq!(v["task"], "verify");
    assert_eq!(v["family"]["dim"], 2);
    assert_eq!(
        v["edges"],
        json!([
            [0, 0],
            [0, 1],
            [1, 2],
            [2, 3],
            [3, 4],
            [4, 5],
            [5, 6],
            [6, 7],
            [7, 8],
            [8, 0]
        ])
    );
    assert_eq!(
        v["family"]["components"],
        json!([
            [
                [[1, 0, 0, 0, 0, 0, 0], 1],
                [[3, 0, 1, 0, 0, 0, 0], -1],
                [[1, 0, 1, 0, 0, 1, 0], 1],
                [[0, 3, 0, 0, 1, 0, 0], -1],
                [[0, 1, 0, 0, 1, 0, 1], 1]
            ],
            [
                [[0, 1, 0, 0, 0, 0, 0], 1],
                [[3, 0, 0, 0, 1, 0, 0], -1],
                [[1, 0, 0, 0, 1, 1, 0], 1],
                [[0, 3, 0, 1, 0, 0, 0], -1],
                [[0, 1, 0, 1, 0, 0, 1], 1]
            ]
        ])
    );
    let p = v["family"]["params"].as_array().unwrap();
    assert_eq!(p.len(), 5);
    let center = [
        q(19) / q(20),
        q(19) / q(20),
        q(19) / q(60),
        q(1),
        q(3) / q(2),
    ];
    let r = &center[0] - read(&p[0][0]);
    for j in 0..5 {
        assert_eq!(p[j].as_array().unwrap().len(), 2);
        assert_eq!(read(&p[j][0]), &center[j] - &r);
        assert_eq!(read(&p[j][1]), &center[j] + &r);
    }
    r
}
fn load(path: &str) -> Value {
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}
// The loss on chart 8 is strictly separated from that on all other charts.
// Check each affine coordinate at the vertices, then bound the two squares.
fn loss_gap(v: &Value, r: &Q) {
    let b = |i| q(i) / q(100);
    for (j, c) in v["charts"].as_array().unwrap().iter().enumerate() {
        let chart = Chart::new(c);
        for u in [-1, 1] {
            for w in [-1, 1] {
                let [x, y] = chart.face(0, u, w);
                if j == 8 {
                    assert!(x.abs() <= b(13) && y.abs() <= b(62));
                } else {
                    assert!(x.abs() <= b(12) && y >= -b(148) && y <= -b(98));
                }
            }
        }
    }
    let y1 = b(100);
    let y2 = b(150);
    let high1 = &y1 - r - b(13).pow(2);
    let high2 = &y2 - r - b(62).pow(2);
    assert!(high1 > q(0) && high2 > q(0));
    let high = (high1.pow(2) + high2.pow(2)) / q(4);
    let low1 = (&y1 + r).max(b(12).pow(2) - (&y1 - r));
    let low2 = (&y2 + r - b(98).pow(2)).max(b(148).pow(2) - (&y2 - r));
    let low = (low1.pow(2) + low2.pow(2)) / q(4);
    assert!(low < b(40) && high > b(55));
    println!("Loss on charts 0..7 <= {low}, loss on chart 8 >= {high}");
}

fn entropy() {
    let x = q(12131497) / q(10000000);
    assert!(x > q(1) && x.pow(8) * (&x - q(1)) < q(1));
    let t = (&x - q(1)) / (&x + q(1));
    let ell = q(2) * (&t + t.pow(3) / q(3) + t.pow(5) / q(5));
    assert!(ell > q(19322) / q(100000));
    println!("Entropy > 19322/100000 by the first three positive terms");
}
fn main() {
    let mut args = std::env::args().skip(1);
    let v = load(&args.next().unwrap());
    let r = validate(&v);
    assert!(run(&v, &r, true));
    loss_gap(&v, &r);
    entropy();
    for extra in args {
        if extra == "--export-min" {
            std::fs::write("min.json", serde_json::to_string(&export_min(&v)).unwrap()).unwrap();
            continue;
        }
        let radius: Q = extra.parse().unwrap();
        assert!(run(&v, &radius, false));
    }
}
#[test]
fn original_witness() {
    let v = load("witness.json");
    let r = validate(&v);
    assert!(run(&v, &r, false));
    loss_gap(&v, &r);
    entropy();
}
#[test]
fn corrupted_chart() {
    let mut v = load("witness.json");
    let r = validate(&v);
    v["charts"][8]["c"][0] = json!("2");
    assert!(!run(&v, &r, false));
}

// Emit the forty scalar obligations in monomial form. The production kernel
// recomputes all Bernstein bounds independently of the face checker above.
// Variables are (z, A, B, D, y1, y2), with z the free face coordinate.
fn export_min(v: &Value) -> Value {
    let charts: Vec<_> = v["charts"]
        .as_array()
        .unwrap()
        .iter()
        .map(Chart::new)
        .collect();
    let mut polys = vec![];
    for edge in v["edges"].as_array().unwrap() {
        let a = edge[0].as_u64().unwrap() as usize;
        let b = edge[1].as_u64().unwrap() as usize;
        for i in 0..2 {
            let orientation = if a == 0 && b == 0 && i == 1 { -1 } else { 1 };
            for s in [-1, 1] {
                let mut terms = vec![json!([[0, 0, 0, 0, 0, 0], "-1"])];
                let center = charts[a].face(i, s, 0);
                for j in 0..2 {
                    let scale = &charts[b].l[i][j] * q(s * orientation);
                    terms.push(json!([
                        [0, 0, 0, 0, 0, 0],
                        (-&scale * &charts[b].c[j]).to_string()
                    ]));
                    for mon in v["family"]["components"][j].as_array().unwrap() {
                        let powers = mon[0].as_array().unwrap();
                        let mut poly = vec![&scale * q(mon[1].as_i64().unwrap())];
                        for k in 0..2 {
                            for _ in 0..powers[k].as_u64().unwrap() {
                                let mut next = vec![q(0); poly.len() + 1];
                                for (h, coeff) in poly.iter().enumerate() {
                                    next[h] += coeff * &center[k];
                                    next[h + 1] += coeff * &charts[a].m[k][1 - i];
                                }
                                poly = next;
                            }
                        }
                        for (h, coeff) in poly.iter().enumerate() {
                            let mut exp = vec![json!(h)];
                            exp.extend_from_slice(&powers[2..]);
                            terms.push(json!([exp, coeff.to_string()]));
                        }
                    }
                }
                polys.push(json!({"deg":[3,1,1,1,1,1], "monomials":terms}));
            }
        }
    }
    let mut cell = vec![json!(["-1", "1"])];
    cell.extend_from_slice(v["family"]["params"].as_array().unwrap());
    json!({"polys":polys,"cells":[cell],"depth":0})
}
