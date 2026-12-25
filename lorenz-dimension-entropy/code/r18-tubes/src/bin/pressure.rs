//! Fixed witness for the 85-tube Lorenz certificate, complementing the G verification.
//! No floating-point exponential is used. Each row weight is rounded down at scale 10^9.
use dynacert::{analysis, input, legacy};
use rug::{Integer, Rational as Q};
use serde_json::Value;

fn main() {
    let raw: Value = serde_json::from_reader(std::io::stdin().lock()).unwrap();
    let gr = input::graph(&legacy::normalize(&raw)).unwrap();
    assert_eq!(gr.vertices.len(), 85);
    assert_eq!(gr.edges.len(), 150);
    let mut weights = vec![vec![0usize; 85]; 85];
    let mut row = vec![];
    for tube in &gr.vertices {
        let c = tube[0].c_min.as_ref().unwrap();
        assert!(c > &0 && tube.iter().all(|t| t.c_min.as_ref() == Some(c)));
        let tau = Q::from(tube.len()) / c;
        assert!(tau <= Q::from((2576, 1000)));
        let x = Q::from((296197, 1000000)) * tau;
        let mut p = Q::from(1);
        for i in (1..=11).rev() {
            p = Q::from(1) - p * &x / i;
        }
        let scaled: Q = p * 1_000_000_000u32;
        let floor = scaled.floor();
        let k = floor.numer().to_usize().unwrap();
        assert!(k > 0 && k < 1_000_000_000);
        row.push(k);
    }
    for (i, j, _) in gr.edges {
        assert_eq!(weights[i][j], 0);
        weights[i][j] = row[i];
    }
    let block = analysis::components(&weights)
        .into_iter()
        .max_by_key(Vec::len)
        .unwrap();
    assert_eq!(block.len(), 38);
    let (lo, _) = analysis::collatz_wielandt(&weights);
    assert!(lo > 1_000_000_000);
    println!("rho floor matrix >= {lo}");
    let mut v = vec![Integer::from(1); 85];
    for it in 0..200 {
        let u: Vec<Integer> = (0..85)
            .map(|i| {
                block
                    .iter()
                    .map(|&j| Integer::from(&v[j] * weights[i][j]))
                    .sum()
            })
            .collect();
        if block
            .iter()
            .all(|&i| v[i] > 0 && u[i] > Integer::from(&v[i] * 1_000_000_000u32))
        {
            println!(
                "B^{} times ones is an exact witness at h=296197/1000000",
                it
            );
            assert_eq!(it, 30);
            println!("Component (zero-based): {block:?}");
            for &i in &block {
                let links: Vec<_> = block
                    .iter()
                    .filter(|&&j| weights[i][j] > 0)
                    .copied()
                    .collect();
                println!("row {} multiplier {} destinations {:?}", i, row[i], links);
            }
            return;
        }
        v = u;
    }
    panic!("fixed witness not found")
}
