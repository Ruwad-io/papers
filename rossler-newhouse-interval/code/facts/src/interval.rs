//! Intervals with binary64 ends.
//!
//! Each operation computes the ends with the processor (rounding to nearest) and then moves each end by one floating-point
//! number outwards. The exact result of the operation on real numbers is therefore in the computed interval. The functions
//! `exp` and `ln` come from the system library; their results are widened by the relative amount 1e-15 (see `exp`).
use std::ops::{Add, Div, Mul, Neg, Sub};

/// The closed interval [l, r].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct I {
    pub l: f64,
    pub r: f64,
}

/// The floating-point number before x.
#[inline]
pub fn dn(x: f64) -> f64 {
    x.next_down()
}

/// The floating-point number after x.
#[inline]
pub fn up(x: f64) -> f64 {
    x.next_up()
}

/// [l, r]. Stops if l > r or if an end is not a number.
pub fn iv(l: f64, r: f64) -> I {
    assert!(l <= r, "empty interval {} {}", l, r);
    I { l, r }
}

/// [x, x]
pub fn pt(x: f64) -> I {
    I { l: x, r: x }
}

/// [-|x|, |x|]
pub fn sym(x: f64) -> I {
    let x = x.abs();
    I { l: -x, r: x }
}

impl I {
    /// Largest absolute value of a point.
    pub fn mag(self) -> f64 {
        self.l.abs().max(self.r.abs())
    }
    /// Smallest absolute value of a point.
    pub fn mig(self) -> f64 {
        if self.l > 0.0 {
            self.l
        } else if self.r < 0.0 {
            -self.r
        } else {
            0.0
        }
    }
    /// A point near the middle. It is only used to choose numbers, never as a bound.
    pub fn mid(self) -> f64 {
        0.5 * (self.l + self.r)
    }
    pub fn has(self, x: f64) -> bool {
        self.l <= x && x <= self.r
    }
    /// Intersection. Stops if it is empty.
    pub fn meet(self, o: I) -> I {
        iv(self.l.max(o.l), self.r.min(o.r))
    }
    pub fn hull(self, o: I) -> I {
        I { l: self.l.min(o.l), r: self.r.max(o.r) }
    }
    /// True if the two closed intervals have a common point.
    pub fn hits(self, o: I) -> bool {
        self.l <= o.r && o.l <= self.r
    }
    /// The set of the absolute values.
    pub fn abs(self) -> I {
        I { l: self.mig(), r: self.mag() }
    }
    /// The set of the squares.
    pub fn sq(self) -> I {
        let a = self.abs();
        I { l: dn(a.l * a.l).max(0.0), r: up(a.r * a.r) }
    }
    /// Exponential. Assumption on the library: relative error less than 5e-16. The product with 1 -+ 1e-15 is rounded too.
    pub fn exp(self) -> I {
        I { l: (self.l.exp() * (1.0 - 1e-15)).max(0.0), r: self.r.exp() * (1.0 + 1e-15) }
    }
    /// Natural logarithm of a positive interval. Same assumption on the library.
    pub fn ln(self) -> I {
        assert!(self.l > 0.0, "logarithm of {:?}", self);
        let f = |x: f64, side: f64| {
            let v = x.ln();
            v + side * (v.abs() * 1e-15 + 1e-300)
        };
        I { l: f(self.l, -1.0), r: f(self.r, 1.0) }
    }
}

impl Add for I {
    type Output = I;
    fn add(self, o: I) -> I {
        I { l: dn(self.l + o.l), r: up(self.r + o.r) }
    }
}

impl Sub for I {
    type Output = I;
    fn sub(self, o: I) -> I {
        I { l: dn(self.l - o.r), r: up(self.r - o.l) }
    }
}

impl Neg for I {
    type Output = I;
    fn neg(self) -> I {
        I { l: -self.r, r: -self.l }
    }
}

/// Hull of the four numbers p, moved outwards. Stops if one of them is not a number (0 times infinity, for example).
fn around(p: [f64; 4]) -> I {
    assert!(p.iter().all(|x| !x.is_nan()), "not a number");
    let (mut a, mut b) = (p[0], p[0]);
    for &x in &p[1..] {
        a = a.min(x);
        b = b.max(x);
    }
    I { l: dn(a), r: up(b) }
}

impl Mul for I {
    type Output = I;
    fn mul(self, o: I) -> I {
        around([self.l * o.l, self.l * o.r, self.r * o.l, self.r * o.r])
    }
}

/// The divisor must not contain 0.
impl Div for I {
    type Output = I;
    fn div(self, o: I) -> I {
        assert!(o.l > 0.0 || o.r < 0.0, "division by {:?}", o);
        around([self.l / o.l, self.l / o.r, self.r / o.l, self.r / o.r])
    }
}

// The second operand is the exact value of a binary64 number.
impl Mul<f64> for I {
    type Output = I;
    fn mul(self, o: f64) -> I {
        self * pt(o)
    }
}

impl Add<f64> for I {
    type Output = I;
    fn add(self, o: f64) -> I {
        self + pt(o)
    }
}

impl Sub<f64> for I {
    type Output = I;
    fn sub(self, o: f64) -> I {
        self - pt(o)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Exact comparison of a product of two binary64 numbers with a third one, by splitting (no overflow in this range).
    #[test]
    fn ends_move_outwards() {
        let third = pt(1.0) / pt(3.0);
        assert!(third.l < third.r && third.has(1.0 / 3.0));
        // 3 * l < 1 < 3 * r, computed exactly: a binary64 number near 1/3 is an integer times 2^-54
        let n = |x: f64| (x * 2f64.powi(54)) as i128;
        assert!(3 * n(third.l) < 1i128 << 54 && 3 * n(third.r) > 1i128 << 54);
        let s = pt(0.1) + pt(0.2);
        assert!(s.l < s.r && s.has(0.1 + 0.2));
    }

    #[test]
    fn products_with_signs() {
        assert!((iv(-2.0, 3.0) * iv(-5.0, 1.0)).has(-15.0));
        assert!((iv(-2.0, 3.0) * iv(-5.0, 1.0)).has(10.0));
        assert_eq!(iv(-2.0, 3.0).abs(), I { l: 0.0, r: 3.0 });
        assert_eq!(iv(-3.0, -2.0).mig(), 2.0);
        assert!(iv(1.0, 2.0).ln().exp().has(1.0) && iv(1.0, 2.0).ln().exp().has(2.0));
    }

    #[test]
    #[should_panic(expected = "division by")]
    fn no_division_by_zero() {
        let _ = pt(1.0) / iv(-1.0, 1.0);
    }

    #[test]
    #[should_panic(expected = "empty interval")]
    fn no_empty_intersection() {
        let _ = iv(0.0, 1.0).meet(iv(2.0, 3.0));
    }

    #[test]
    #[should_panic(expected = "empty interval")]
    fn no_nan() {
        let _ = iv(f64::NAN, 1.0);
    }
}
