//! Extension du contrôle G aux rencontres orientées de z = 17 dans le certificat Lorenz 18.
use dynacert::{analysis, graph, input, legacy, slice::Slice};
use rug::Rational as Q;
use serde_json::{json, Value};

fn bounds(tr: &Slice, axis: usize) -> [Q; 2] {
    let mut lo = tr.gamma[axis][0].clone();
    let mut hi = lo.clone();
    for c in &tr.gamma[axis][1..] {
        if c < &0 {
            lo += c;
        } else {
            hi += c;
        }
    }
    let r = tr.e[axis]
        .iter()
        .flatten()
        .fold(Q::new(), |s, c| s + c.clone().abs());
    [lo - &r, hi + r]
}

fn token(tr: &Slice) -> char {
    assert_eq!(tr.a, vec![vec![Q::from(1)]; 2]);
    let [lo, hi] = bounds(tr, 2);
    if hi < 17 {
        return '-';
    }
    if lo > 17 {
        return '+';
    }
    let x = bounds(tr, 0);
    let y = bounds(tr, 1);
    let mut up = true;
    let mut down = true;
    for a in &x {
        for b in &y {
            let v = Q::from(a * b) * 3i32;
            up &= v > 136;
            down &= v < 136;
        }
    }
    if up {
        'U'
    } else if down {
        'D'
    } else {
        '?'
    }
}

type Face = (graph::VecQ, graph::Mat);
fn separated(a: &Face, b: &Face) -> bool {
    for m in [&a.1, &b.1] {
        for j in 0..2 {
            let det = |x: &Q, y: &Q| (Q::from(&m[0][j] * y) - Q::from(&m[1][j] * x)).abs();
            let d = det(&Q::from(&a.0[0] - &b.0[0]), &Q::from(&a.0[1] - &b.0[1]));
            let mut r = Q::new();
            for e in [&a.1, &b.1] {
                for k in 0..2 {
                    r += det(&e[0][k], &e[1][k]);
                }
            }
            if d > r {
                return true;
            }
        }
    }
    false
}

fn main() {
    let raw: Value = serde_json::from_reader(std::io::stdin().lock()).unwrap();
    let v = legacy::normalize(&raw);
    assert_eq!(v["n"], 3);
    assert_eq!(
        v["field"],
        json!([
            [[[1, 0, 0], "-10"], [[0, 1, 0], "10"]],
            [[[1, 0, 0], "18"], [[0, 1, 0], "-1"], [[1, 0, 1], "-1"]],
            [[[1, 1, 0], "1"], [[0, 0, 1], "-8/3"]]
        ])
    );
    let gr = input::graph(&v).unwrap();
    let id = graph::Affine::identity(3);
    let mut sym = graph::Affine::identity(3);
    sym.m[0][0] = Q::from(-1);
    sym.m[1][1] = Q::from(-1);
    let n = gr.vertices.len();
    let mut adj = vec![vec![0usize; n]; n];
    for (i, j, g) in &gr.edges {
        assert!(g.b == id.b && (g.m == id.m || g.m == sym.m));
        assert_eq!(adj[*i][*j], 0);
        adj[*i][*j] = 1;
    }
    let (lo, _) = analysis::collatz_wielandt(&adj);
    println!("rho >= {lo}");
    assert!(lo > Q::from((209064, 100000)));
    let mut faces = Vec::new();
    for (i, slices) in gr.vertices.iter().enumerate() {
        let mut p = graph::end(&slices[0], &Q::new());
        let out = graph::end(slices.last().unwrap(), &Q::from(1));
        for f in [&p, &out] {
            assert_eq!(f.0[2], 17);
            assert!(f.1[2].iter().all(|q| q == &0));
        }
        faces.push(p.clone());
        p.0[0] *= -1;
        p.0[1] *= -1;
        faces.push(p);
        let mut chars: Vec<_> = slices.iter().map(token).collect();
        chars.dedup();
        let s: String = chars.iter().collect();
        assert_eq!(s, "D-U+D-U+D", "tube {i}");
    }
    for (i, p) in faces.iter().enumerate() {
        for (j, q) in faces[..i].iter().enumerate() {
            assert!(separated(p, q), "overlap {i} {j}");
        }
    }
    println!(
        "faces {} slices {} edges {}",
        faces.len(),
        gr.vertices.iter().map(Vec::len).sum::<usize>(),
        gr.edges.len()
    );
    if !std::env::args().any(|a| a == "--geometry-only") {
        let r = graph::verify_graph(&gr, 10, 4);
        assert!(r.ok(), "{}", graph::report_json(&r));
        assert_eq!(r.adjacency, adj);
        println!("G ok");
    } else {
        println!("Geometry only. G conditions not checked.");
    }
}

#[test]
fn rejects_contact_at_zero_derivative() {
    // At x=4, y=34/3, z=17 the section derivative is exactly zero.
    let mut tr = Slice {
        n: 3,
        field: vec![],
        gamma: vec![vec![Q::from(4)], vec![Q::from(11)], vec![Q::from(17)]],
        e: vec![vec![vec![Q::new()]; 2]; 3],
        a: vec![vec![Q::from(1)]; 2],
        c_min: None,
    };
    assert_eq!(token(&tr), 'D');
    tr.gamma[1][0] = Q::from((34, 3));
    assert_eq!(token(&tr), '?');
    tr.gamma[1][0] = Q::from(12);
    assert_eq!(token(&tr), 'U');
}
#[test]
fn rejects_touching_rectangles() {
    let a = (vec![Q::new(); 2], graph::Affine::identity(2).m);
    let mut b = a.clone();
    b.0[0] = Q::from(2);
    assert!(!separated(&a, &b));
    b.0[0] = Q::from((201, 100));
    assert!(separated(&a, &b));
}
