//! Check the four section projections and the seven disjoint observation bands.
//! All intervals are specific to symmetric.json. No integration is performed.
use serde_json::Value;
const U: i128 = 1_000_000;
const D: i128 = 1 << 66;

fn dyadic(x: &Value) -> i128 {
    let v = x.as_str().unwrap();
    let (a, b) = v.split_once('/').unwrap_or((v, "1"));
    let b: i128 = b.parse().unwrap();
    assert!(b > 0 && D % b == 0);
    a.parse::<i128>().unwrap() * (D / b)
}

fn check(data: &Value) {
    // All bounds are in millionths. Last two columns concern the noisy readings.
    let boxes: [(i128, i128, i128, i128, i128); 4] = [
        (803, -422, 422, -640, 640),
        (2536, -1334, -489, 650, 1940),
        (224730, -113140, -112451, 145000, 170000),
        (12843, -6753, -5909, 8300, 9700),
    ];
    let charts = data["charts"].as_array().unwrap();
    assert_eq!(charts.len(), boxes.len());
    let mut bands = vec![];
    for (i, (x, lo, hi, l, h)) in boxes.into_iter().enumerate() {
        let c = &charts[i];
        for (j, a, b) in [(0, -x, x), (1, lo, hi)] {
            let center = dyadic(&c["c"][j]);
            let row = c["m"][j].as_array().unwrap();
            assert_eq!(row.len(), 2);
            let r = row.iter().map(|z| dyadic(z).abs()).sum::<i128>();
            assert!(a * D <= (center - r) * U && (center + r) * U <= b * D);
        }
        let pi_min = if i == 2 { 690000_i128 } else { 707000 };
        let pi_max = 708000_i128;
        assert!(2 * (pi_min.pow(2) + lo.pow(2)) * U.pow(2) + x.pow(4) < U.pow(4));
        assert!(2 * pi_max.pow(2) > U.pow(2));
        // Compare errors after multiplication by 100 U^4.
        let error = 50 * x.pow(4) + 2 * (x + U / 100).pow(3) * U + 40 * 100 * U.pow(3);
        assert!(2 * (-lo) * pi_max * 100 * U.pow(2) + error < h * 100 * U.pow(3));
        if i != 0 {
            assert!(2 * (-hi) * pi_min * 100 * U.pow(2) > l * 100 * U.pow(3) + error);
            bands.push((-h, -l));
        }
        bands.push((l, h));
    }
    bands.sort_unstable();
    assert!(bands.windows(2).all(|pair| pair[0].1 < pair[1].0));
    println!("Certified bands for 10^6 (p1^2 - 1/2) including both errors: {bands:?}");
}

fn input() -> Value {
    serde_json::from_str(include_str!("../../symmetric.json")).unwrap()
}
fn main() {
    check(&input())
}

#[test]
fn archived() {
    check(&input())
}
#[test]
#[should_panic]
fn displaced() {
    let mut d = input();
    d["charts"][1]["c"][1] = Value::from("0");
    check(&d)
}
