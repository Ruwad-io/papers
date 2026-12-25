//! Exact check of the flow-time pressure inequality for the two-branch
//! horseshoe of the classical Lorenz flow (r = 28).
//! Inputs: flight-time upper bounds U1 = 0.877321, U2 = 1.600236 (Lemma of T, CAPD),
//! and a candidate rate h. For odd K the Taylor polynomial of exp(-x) of degree K
//! is a lower bound of exp(-x) for x >= 0 (remainder (-x)^{K+1} e^{-xi}/(K+1)! >= 0).
//! With b_i = floor(10^9 * T_K(h U_i)) <= 10^9 e^{-h U_i}, the vector v = (b_1, b_2) satisfies
//! e^{-h U_i}(v_1 + v_2) > v_i for both i as soon as b_1 + b_2 > 10^9 (full 2-shift).
//! Hence M(h) v > v componentwise with M(h)_{ij} = e^{-h U_i}.
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn taylor_exp_neg(x: &BigRational, k_max: u32) -> BigRational {
    let mut sum = BigRational::zero();
    let mut term = BigRational::one();
    for k in 0..=k_max {
        if k > 0 {
            term = -term * x / BigRational::from_integer(BigInt::from(k));
        }
        sum += &term;
    }
    sum
}

fn floor_scaled(x: &BigRational, scale: i64) -> BigInt {
    let y = x * BigRational::from_integer(BigInt::from(scale));
    y.numer().div_floor(y.denom())
}

fn main() {
    let u = [q(877_321, 1_000_000), q(1_600_236, 1_000_000)];
    let k_max = 15u32; // odd
    assert!(k_max % 2 == 1);
    let scale: i64 = 1_000_000_000;
    let args: Vec<String> = std::env::args().collect();
    let h_num: i64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(576_960);
    let h = q(h_num, 1_000_000);
    let mut b = Vec::new();
    for ui in &u {
        let x = &h * ui;
        assert!(!x.is_negative());
        b.push(floor_scaled(&taylor_exp_neg(&x, k_max), scale));
    }
    let total = &b[0] + &b[1];
    println!("h = {}/1000000, Taylor degree {}", h_num, k_max);
    println!("U1 = 877321/10^6, U2 = 1600236/10^6");
    println!("b1 = {}, b2 = {}, b1 + b2 = {}", b[0], b[1], total);
    let ok = total > BigInt::from(scale);
    println!("b1 + b2 > 10^9 : {}", ok);
    if ok {
        println!("WITNESS h = {}/1000000", h_num);
    } else {
        std::process::exit(1);
    }
}
