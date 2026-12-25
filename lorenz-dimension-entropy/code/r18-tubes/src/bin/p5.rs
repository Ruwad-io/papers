//! Recount by the Bernstein convex hull of each of the four longitudinal edges.
use dynacert::poly::bernstein_matrix;
use rug::Rational as Q;
use serde_json::{json, Value};

fn range(s: &Value, j: usize, mat: &[Vec<Q>]) -> [Q; 2] {
    let q = |x: &Value| x.as_str().unwrap().parse::<Q>().unwrap();
    let coefficients = |v: &Value| v.as_array().unwrap().iter().map(q).collect::<Vec<_>>();
    let g = coefficients(&s["gamma"][j]);
    let u = coefficients(&s["E"][j][0]);
    let v = coefficients(&s["E"][j][1]);
    assert!([&g, &u, &v].iter().all(|l| l.len() <= mat.len()));
    let mut a = Vec::new();
    for row in mat {
        let b = |z: &[Q]| {
            z.iter()
                .zip(row)
                .fold(Q::new(), |r, (x, y)| r + Q::from(x * y))
        };
        let c = b(&g);
        let r = b(&u).abs() + b(&v).abs();
        a.push(Q::from(&c - &r));
        a.push(c + r);
    }
    [
        a.iter().min().unwrap().clone(),
        a.into_iter().max().unwrap(),
    ]
}

fn main() {
    let data: Value = serde_json::from_reader(std::io::stdin().lock()).unwrap();
    let mut total = 0;
    let mut cross = 0;
    let mut min = Q::from(1000);
    let mat = bernstein_matrix(5);
    let vertices = data["sommets"].as_array().unwrap();
    assert_eq!(vertices.len(), 85);
    for v in vertices {
        let mut word = Vec::new();
        for s in v["tranches"].as_array().unwrap() {
            assert_eq!(s["a"], json!([["1"], ["1"]]));
            total += 1;
            let [a, b] = range(s, 2, &mat);
            let label = if a > 17 {
                '+'
            } else if b < 17 {
                '-'
            } else {
                cross += 1;
                let mut d = Vec::new();
                for x in range(s, 0, &mat) {
                    for y in range(s, 1, &mat) {
                        d.push(Q::from(&x * &y) - Q::from((136, 3)));
                    }
                }
                let l = if d.iter().all(|c| c > &0) {
                    'U'
                } else if d.iter().all(|c| c < &0) {
                    'D'
                } else {
                    panic!("tangent candidate")
                };
                min = min.min(d.into_iter().map(Q::abs).min().unwrap());
                l
            };
            word.push(label);
        }
        word.dedup();
        assert_eq!(word.iter().collect::<String>(), "D-U+D-U+D");
    }
    assert_eq!(total, 18681);
    assert_eq!(cross, 430);
    assert!(min > 45);
    println!(
        "tranches {total}, candidates {cross}, |dz/dt| >= {} (diagnostic)",
        min.to_f64()
    );
    let mut reach = [[false; 85]; 85];
    let mut edges = Vec::new();
    for item in data["aretes"].as_array().unwrap() {
        let (i, j) = (
            item["de"].as_u64().unwrap() as usize,
            item["vers"].as_u64().unwrap() as usize,
        );
        assert!(!reach[i][j]);
        reach[i][j] = true;
        edges.push((i, j));
    }
    assert_eq!(edges.len(), 150);
    for k in 0..85 {
        for i in 0..85 {
            for j in 0..85 {
                reach[i][j] |= reach[i][k] && reach[k][j];
            }
        }
    }
    let block = (0..85)
        .map(|i| {
            (0..85)
                .filter(|&j| reach[i][j] && reach[j][i])
                .collect::<Vec<_>>()
        })
        .max_by_key(Vec::len)
        .unwrap();
    assert_eq!(block.len(), 38);
    let mut x = [0u128; 85];
    for &i in &block {
        x[i] = 1;
    }
    let mut ok = false;
    for k in 1..100 {
        let mut y = [0u128; 85];
        for &(i, j) in &edges {
            if x[i] > 0 {
                y[i] = y[i].checked_add(x[j]).unwrap();
            }
        }
        if block
            .iter()
            .all(|&i| y[i].checked_mul(100000).unwrap() > x[i].checked_mul(209064).unwrap())
        {
            println!("positive vector A^{} 1 on the block suffices", k - 1);
            ok = true;
            break;
        }
        x = y;
    }
    assert!(ok);
}
