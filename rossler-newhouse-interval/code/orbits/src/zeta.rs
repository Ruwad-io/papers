//! The function zeta0 of the article (Chebyshev polynomial of degree 14) and its derivative, in fixed point numbers.
//!
//! No error bound is needed: the start point and the start vector of an orbit can be chosen freely. Later the derivative is used
//! only to choose a direction, whose difference to the previous direction is computed.
use rug::{Float, Integer};

/// The interval of the Chebyshev polynomials, and the coefficients: the same numbers as in `capd/zeta0.h`.
const LOW: f64 = -10.62;
const HIGH: f64 = -3.05;
#[rustfmt::skip]
const GAMMA: [f64; 15] = [
    3.0465879470217755e-2, 1.9488130321445487e-3, 1.3789397461584952e-4, 1.2936851193427223e-5, 1.4140149023753197e-6,
    1.7186378774825996e-7, 2.3780131218323226e-8, 4.471751629724745e-9, 1.5089839376153912e-9, 7.938629412251892e-10,
    4.955031588055143e-10, 3.050439174446622e-10, 1.937316501056424e-10, 1.0645374672511076e-10, 5.977004329583705e-11,
];

/// zeta0(y) and zeta0'(y).
pub fn zeta(y: &Integer, p: u32) -> (Integer, Integer) {
    let q = p + 64;
    let number = |x: f64| Float::with_val(q, x);
    let y = Float::with_val(q, y) >> p;
    let width = number(HIGH) - number(LOW);
    let t = (y * 2u32 - number(LOW) - number(HIGH)) / &width;
    // Chebyshev polynomials and their derivatives
    let mut f = vec![number(1.0), t.clone()];
    let mut d = vec![number(0.0), number(1.0)];
    for k in 2..GAMMA.len() {
        let new_f = Float::with_val(q, &f[k - 1] * &t) * 2u32 - &f[k - 2];
        let new_d = Float::with_val(q, &d[k - 1] * &t) * 2u32 + Float::with_val(q, &f[k - 1] * 2u32) - &d[k - 2];
        f.push(new_f);
        d.push(new_d);
    }
    let mut z = Float::new(q);
    let mut dz = Float::new(q);
    for k in 0..GAMMA.len() {
        z += Float::with_val(q, &f[k] * GAMMA[k]);
        dz += Float::with_val(q, &d[k] * GAMMA[k]);
    }
    dz *= 2u32;
    dz /= &width;
    ((z << p).to_integer().unwrap(), (dz << p).to_integer().unwrap())
}
