// Interval arithmetic on f64, shared by every Rust program of this folder.
//
// Each operation is computed in double precision (rounded to nearest) and then widened by one floating-point
// number on each side with next_down / next_up. The result therefore contains the exact interval. No other
// source of rounding error exists in the programs: every inequality that they print is tested on such
// intervals, or on bounds rounded outward with dn (down) and up (up).
//
// Also here: the constants a=7/5, b=3/10 as intervals, the map F and its inverse on boxes, and the test that
// a box is outside the quadrilateral Q of the Hénon map.
//
// An error in this file would affect all facts (C2) to (C11).

#[derive(Clone, Copy, Debug)]
pub struct I {
    pub lo: f64,
    pub hi: f64,
}
/// next floating-point number below
#[inline(always)]
pub fn dn(x: f64) -> f64 {
    x.next_down()
}
/// next floating-point number above
#[inline(always)]
pub fn up(x: f64) -> f64 {
    x.next_up()
}
/// interval [a,b]
#[inline(always)]
pub fn iv(a: f64, b: f64) -> I {
    I { lo: a, hi: b }
}
/// interval reduced to one point
#[inline(always)]
pub fn pt(a: f64) -> I {
    I { lo: a, hi: a }
}
/// the decimal constant n/d, with n and d exact integers
pub fn q(n: i64, d: i64) -> I {
    let v = n as f64 / d as f64;
    iv(dn(v), up(v))
}
impl std::ops::Add for I {
    type Output = I;
    #[inline(always)]
    fn add(self, o: I) -> I {
        iv(dn(self.lo + o.lo), up(self.hi + o.hi))
    }
}
impl std::ops::Sub for I {
    type Output = I;
    #[inline(always)]
    fn sub(self, o: I) -> I {
        iv(dn(self.lo - o.hi), up(self.hi - o.lo))
    }
}
impl std::ops::Neg for I {
    type Output = I;
    #[inline(always)]
    fn neg(self) -> I {
        iv(-self.hi, -self.lo)
    }
}
impl std::ops::Mul for I {
    type Output = I;
    #[inline(always)]
    fn mul(self, o: I) -> I {
        let (a, b, c, d) = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi);
        iv(dn(a.min(b).min(c.min(d))), up(a.max(b).max(c.max(d))))
    }
}
impl std::ops::Div for I {
    type Output = I;
    /// division; the whole line if the divisor contains 0
    #[inline(always)]
    fn div(self, o: I) -> I {
        if o.lo <= 0. && o.hi >= 0. {
            return iv(f64::NEG_INFINITY, f64::INFINITY);
        }
        let (a, b, c, d) = (self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi);
        iv(dn(a.min(b).min(c.min(d))), up(a.max(b).max(c.max(d))))
    }
}
impl I {
    /// largest absolute value
    #[inline(always)]
    pub fn mag(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    /// smallest absolute value
    #[inline(always)]
    pub fn mig(self) -> f64 {
        if self.lo <= 0. && self.hi >= 0. {
            0.
        } else {
            self.lo.abs().min(self.hi.abs())
        }
    }
    /// square
    #[inline(always)]
    pub fn sq(self) -> I {
        let (a, b) = (self.mig(), self.mag());
        iv(dn(a * a).max(0.), up(b * b))
    }
    /// square root (of the part >=0)
    #[inline(always)]
    pub fn sqrt(self) -> I {
        iv(dn(self.lo.max(0.).sqrt()).max(0.), up(self.hi.sqrt()))
    }
    /// smallest interval that contains both
    #[inline(always)]
    pub fn hull(self, o: I) -> I {
        iv(self.lo.min(o.lo), self.hi.max(o.hi))
    }
    /// intersection; None if it is empty
    #[inline(always)]
    pub fn meet(self, o: I) -> Option<I> {
        let r = iv(self.lo.max(o.lo), self.hi.min(o.hi));
        if r.lo <= r.hi {
            Some(r)
        } else {
            None
        }
    }
    /// width, rounded up
    #[inline(always)]
    pub fn w(self) -> f64 {
        self.hi - self.lo
    }
    /// a point near the middle
    #[inline(always)]
    pub fn mid(self) -> f64 {
        0.5 * (self.lo + self.hi)
    }
    /// absolute value
    #[inline(always)]
    pub fn abs(self) -> I {
        iv(self.mig(), self.mag())
    }
}
#[derive(Clone, Copy)]
pub struct C {
    pub a14: I,
    pub a28: I,
    pub b: I,
    pub c084: I,
}
/// the constants of the map: a14=1.4, b=.3, a28=2.8, c084=.84
pub fn consts() -> C {
    C { a14: q(7, 5), a28: q(14, 5), b: q(3, 10), c084: q(21, 25) }
}
/// image of a box under F; each component is the exact range up to rounding
#[inline(always)]
pub fn f(c: &C, x: I, y: I) -> (I, I) {
    (pt(1.) - c.a14 * x.sq() + y, c.b * x)
}
/// image of a box under the inverse map
#[inline(always)]
pub fn finv(c: &C, x: I, y: I) -> (I, I) {
    let u = y / c.b;
    (u, x - pt(1.) + c.a14 * u.sq())
}
/// true if the box is certainly outside the quadrilateral Q of the Hénon map
pub fn outside_q(x: I, y: I) -> bool {
    const V: [(i64, i64); 4] = [(-1330, 420), (1320, 133), (1245, -140), (-1060, -500)];
    for k in 0..4 {
        let (p, r) = (V[k], V[(k + 1) % 4]);
        let (px, py) = (q(p.0, 1000), q(p.1, 1000));
        let (dx, dy) = (q(r.0 - p.0, 1000), q(r.1 - p.1, 1000));
        // vertices in clockwise order: the interior is on the right, so (r-p)x(z-p)<=0 inside
        let s = dx * (y - py) - dy * (x - px);
        if s.lo > 0. {
            return true;
        }
    }
    false
}
