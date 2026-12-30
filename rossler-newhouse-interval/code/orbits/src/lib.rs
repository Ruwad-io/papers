//! Validated high-precision return map of the Rossler system
//!
//!     x' = -(y+z),   y' = x + y/5,   z' = 1/5 + z (x - 57/10)        on the section {x = 0, x' > 0}.
//!
//! Numbers. Points and vectors are fixed point numbers: an integer N stands for N 2^-p, and one ulp is 2^-p. Error bounds are
//! ordinary binary64 numbers. They are multiplied by `UP` = 1 + 1e-9 after each group of operations. A group has at most a few
//! hundred roundings of relative size 2^-53, so the result is an upper bound.
//!
//! One step. For a step of length h the solution X(s), 0 <= s <= 1, of X' = h f(X) is approximated by the polynomial
//! u(s) = A_0 + A_1 s + ... + A_n s^n. Its coefficients come from the Taylor recursion, computed with truncations. The defect
//!
//!     delta(s) = u'(s) - h f(u(s))
//!
//! is again a polynomial, because f is quadratic. For k < n its coefficient of s^k is a rounding error of the recursion, at most
//! (k+4) ulp. For k >= n it is -h times the sum of the products Z_i X_j with i+j = k, and these are added in absolute value.
//! The error e = X - u satisfies e' = h (Df(u) e + (0, 0, e_z e_x)) - delta. In the maximum norm the logarithmic norm of Df is at
//! most mu = max(2, x - c + |z|) (rows of the matrix), so
//!
//!     |e(1)| <= exp(h mu) (|e(0)| + sum of |delta_k|).
//!
//! The quadratic term is included in mu, where |e| is added twice. The variational equations v' = Df(x) v are treated in the same
//! way, with the additional defect h (|v_z| + |v_x|) |e|.
//!
//! Nothing here depends on how the step length is chosen: a bad choice gives a large defect.
use rug::{ops::*, Assign, Float, Integer};
use std::ops::ShrAssign;

pub mod zeta;

/// Step lengths are multiples of 2^-STEP_BITS.
const STEP_BITS: u32 = 12;
/// Factor for the rounding errors in binary64.
const UP: f64 = 1.0 + 1e-9;

pub fn ulp(p: u32) -> f64 {
    2f64.powi(-(p as i32))
}

/// Upper bound for |a| 2^-p in binary64.
pub fn upper(a: &Integer, p: u32) -> f64 {
    if a.is_zero() {
        return 0.0;
    }
    let (m, e) = a.to_f64_exp();
    (m.abs() * UP) * 2f64.powi(e as i32 - p as i32)
}

/// a 2^-p in binary64, with a relative error less than 2^-52.
pub fn value(a: &Integer, p: u32) -> f64 {
    if a.is_zero() {
        return 0.0;
    }
    let (m, e) = a.to_f64_exp();
    m * 2f64.powi(e as i32 - p as i32)
}

/// The decimal number `s` as a fixed point number.
pub fn parse(s: &str, p: u32) -> Integer {
    let f = Float::with_val(p + 64, Float::parse(s).unwrap()) << p;
    f.to_integer().unwrap()
}

/// Division by 2^b, rounded down: error less than 1 ulp.
fn shift_right(a: &mut Integer, b: u32) {
    a.shr_assign(b)
}

/// Division by d, rounded down: error less than 1 ulp.
fn divide(a: &mut Integer, d: u32) {
    if d != 1 {
        let r = a.mod_u(d);
        *a -= r;
        a.div_exact_u_mut(d);
    }
}

/// The polynomials of one step: `a[i][k]` is the coefficient of s^k of the component i. The components are x, y, z and then
/// (v_x, v_y, v_z) for each transported vector. `tail[i]` bounds the sum of |delta_k| over k >= n for the component i.
struct Step {
    a: Vec<Vec<Integer>>,
    tail: Vec<f64>,
}

/// The integrator with p binary digits and polynomials of degree n.
pub struct Integrator {
    pub p: u32,
    pub n: usize,
}

/// Result of one return: the point (y,z) with error at most `e` in the maximum norm, the images of the vectors with error at most
/// `ev`, and the return time (not rigorous).
pub struct Return {
    pub y: Integer,
    pub z: Integer,
    pub v: Vec<[Integer; 2]>,
    pub e: f64,
    pub ev: f64,
    pub time: f64,
}

/// Bounds in binary64 for x, y, z on a step.
#[derive(Clone, Copy)]
struct Range {
    l: f64,
    r: f64,
}

impl Range {
    fn mag(self) -> f64 {
        self.l.abs().max(self.r.abs())
    }
}

/// Error bounds during one step.
struct Errors {
    /// error of the point and of the vectors at the end of the step; both are bounds for the whole step, too
    point: f64,
    vector: f64,
    /// bound for the components of the vectors on the step
    size: f64,
}

impl Integrator {
    pub fn new(p: u32) -> Integrator {
        Integrator { p, n: (p as f64 * 0.36) as usize + 6 }
    }

    /// Taylor coefficients for the step h = hn 2^-STEP_BITS from the point u.
    fn step(&self, u: &[Integer], hn: u32) -> Step {
        let (p, n) = (self.p, self.n);
        let vectors = u.len() / 3 - 1;
        let mut a: Vec<Vec<Integer>> = u
            .iter()
            .map(|x| {
                let mut v = Vec::with_capacity(n + 1);
                v.push(x.clone());
                v
            })
            .collect();
        let mut t = Integer::new();
        let mut c = Integer::new();
        for k in 0..n {
            // the new coefficient is h/(k+1) times the coefficient of s^k of the right-hand side
            let finish = |r: &mut Integer| {
                *r *= hn;
                shift_right(r, STEP_BITS);
                divide(r, (k + 1) as u32);
            };
            for b in 0..=vectors {
                // block 0: the point; the others: the vectors, with the linearized equation
                let o = 3 * b;
                // -(y+z)
                t.assign(&a[o + 1][k] + &a[o + 2][k]);
                t.neg_assign();
                finish(&mut t);
                let new_x = t.clone();
                // x + y/5
                t.assign(&a[o + 1][k]);
                divide(&mut t, 5);
                t += &a[o][k];
                finish(&mut t);
                let new_y = t.clone();
                // z x, or v_z x + z v_x
                c.assign(0);
                if b == 0 {
                    for i in 0..=k {
                        c += &a[2][i] * &a[0][k - i];
                    }
                } else {
                    for i in 0..=k {
                        c += &a[o + 2][i] * &a[0][k - i];
                        c += &a[2][i] * &a[o][k - i];
                    }
                }
                shift_right(&mut c, p);
                // - 57 z/10, and + 1/5 for the point
                t.assign(&a[o + 2][k] * 57u32);
                divide(&mut t, 10);
                c -= &t;
                if b == 0 && k == 0 {
                    let mut fifth = Integer::from(1) << p;
                    divide(&mut fifth, 5);
                    c += fifth;
                }
                finish(&mut c);
                let new_z = c.clone();
                a[o].push(new_x);
                a[o + 1].push(new_y);
                a[o + 2].push(new_z);
            }
        }
        let tail = self.tail(&a, hn);
        Step { a, tail }
    }

    /// Bound for the sum of the coefficients of order >= n of the defect, for each component.
    fn tail(&self, a: &[Vec<Integer>], hn: u32) -> Vec<f64> {
        let n = self.n;
        let h = hn as f64 / (1u32 << STEP_BITS) as f64;
        let f: Vec<Vec<f64>> = a.iter().map(|v| v.iter().map(|x| upper(x, self.p)).collect()).collect();
        // sum of x_i y_j over i+j >= n
        let products = |x: &[f64], y: &[f64]| {
            let mut sum = 0.0;
            let mut suffix = 0.0;
            for i in 0..=n {
                suffix += y[n - i];
                sum += x[i] * suffix;
            }
            sum * UP * UP
        };
        let mut tail = vec![0.0; a.len()];
        tail[2] = h * UP * products(&f[2], &f[0]);
        for o in (3..a.len()).step_by(3) {
            tail[o + 2] = h * UP * (products(&f[o + 2], &f[0]) + products(&f[2], &f[o]));
        }
        // linear terms of order n
        for o in (0..a.len()).step_by(3) {
            let linear = [f[o + 1][n] + f[o + 2][n], f[o][n] + f[o + 1][n], 6.0 * f[o + 2][n]];
            let linear = h * UP * linear.iter().cloned().fold(0.0, f64::max);
            for t in &mut tail[o..o + 3] {
                *t += linear;
            }
        }
        tail
    }

    /// Value of a polynomial with coefficients c at s in [0,1] (Horner). The rounding error is at most n + 2 ulp.
    fn eval_at(&self, c: &[Integer], s: &Integer) -> Integer {
        let mut r = c[c.len() - 1].clone();
        for a in c[..c.len() - 1].iter().rev() {
            r *= s;
            shift_right(&mut r, self.p);
            r += a;
        }
        r
    }

    /// Value at s = 1.
    fn eval_end(&self, c: &[Integer]) -> Integer {
        let mut r = Integer::new();
        for a in c {
            r += a;
        }
        r
    }

    /// Error bounds at the end of the step, for errors e and ev at its beginning.
    fn errors(&self, c: &Step, h: f64, x: Range, z: Range, e: f64, ev: f64) -> Errors {
        let max = |v: &[f64]| v.iter().cloned().fold(0.0, f64::max);
        // logarithmic norm
        let mu = 2f64.max(x.r - 5.7 + z.mag() + 2.0 * e) * UP;
        let growth = (h * mu).exp() * UP;
        let size =
            c.a[3..].iter().map(|v| v.iter().map(|x| upper(x, self.p)).sum::<f64>()).fold(0.0, f64::max) * UP + ev;
        // sum of (k+4) ulp over k < n
        let rounding = 0.5 * (self.n as f64 + 8.0) * (self.n as f64 + 8.0) * ulp(self.p);
        let defect = (max(&c.tail[..3]) + rounding) * UP;
        let defect_v = (max(&c.tail[3..]) + 2.0 * rounding) * UP;
        let point = growth * (e + defect) * UP;
        let vector = growth * (ev + defect_v + h * 2.0 * (size + 1.0) * point) * UP;
        Errors { point, vector, size }
    }

    /// One full return, from the point (0,y,z) with the tangent vectors (0,v_y,v_z), which are taken as exact.
    pub fn first_return(&self, y: &Integer, z: &Integer, vectors: &[[Integer; 2]]) -> Return {
        let (p, n) = (self.p, self.n);
        let mut u = vec![Integer::new(), y.clone(), z.clone()];
        for v in vectors {
            u.extend([Integer::new(), v[0].clone(), v[1].clone()]);
        }
        let (mut e, mut ev, mut time) = (0.0f64, 0.0f64, 0.0);
        // largest step length; it is reduced near a zero of x where the sign of x' is not clear
        let mut cap = 2048u32;
        // the orbit has crossed x = 0 downwards
        let mut below = false;
        let mut first = true;
        let ratio = 2f64.powf(-(p as f64) / (n as f64));
        loop {
            // The step length comes from an estimate of the radius of convergence. This is a heuristic choice.
            let r = radius(value(&u[0], p), value(&u[1], p), value(&u[2], p));
            let hn = (r * ratio * 0.9 * (1u32 << STEP_BITS) as f64).min(cap as f64).max(1.0) as u32;
            let c = self.step(&u, hn);
            let h = hn as f64 / (1u32 << STEP_BITS) as f64;
            // bounds for x, y, z on the step: A_0 plus or minus the sum of the other coefficients. The factor UP and the term
            // 1e-9 |A_0| pay for the growth of the error during the step (see the assertion below).
            let range = |i: usize| {
                let a0 = value(&c.a[i][0], p);
                let r: f64 = c.a[i][1..].iter().map(|x| upper(x, p)).sum::<f64>() * UP + a0.abs() * 1e-9 + e + 1e-300;
                Range { l: a0 - r, r: a0 + r }
            };
            let (x, y, z) = (range(0), range(1), range(2));
            // x' = -(y+z)
            let dx = Range { l: -(y.r + z.r), r: -(y.l + z.l) };
            let new = self.errors(&c, h, x, z, e, ev);
            assert!(
                [x, y, z].iter().all(|i| new.point < 1e-10 * (i.r - i.l)),
                "error larger than the slack of the ranges"
            );
            let x_end = value(&self.eval_end(&c.a[0]), p);
            if first {
                assert!(dx.l > 0.0, "first step: x' is not > 0");
                assert!(x_end > 0.0);
                first = false;
            } else if x.l <= 0.0 && x.r >= 0.0 {
                // x can vanish on this step. Its sign at both ends must be clear.
                let x_start = value(&c.a[0][0], p);
                assert!(x_start.abs() > 1e-20 && x_end.abs() > 1e-20 && new.point < 1e-21, "sign of x");
                if dx.l > 0.0 {
                    if x_start < 0.0 && x_end > 0.0 {
                        // x is increasing on the step and vanishes once: this is the return
                        assert!(below);
                        return self.arrive(&c, [x, y, z], dx.l, new, time, h);
                    }
                } else if dx.r < 0.0 {
                    if x_start > 0.0 && x_end < 0.0 {
                        assert!(!below, "second crossing downwards");
                        below = true;
                    }
                } else {
                    // the signs of x and x' are not clear: shorter step
                    cap = hn / 2;
                    assert!(cap > 1, "x and x' both undecided");
                    continue;
                }
            }
            let evaluation = 2.0 * (n as f64 + 2.0) * ulp(p);
            u = c.a.iter().map(|v| self.eval_end(v)).collect();
            e = (new.point + evaluation) * UP;
            ev = (new.vector + evaluation) * UP;
            time += h;
            cap = 2048;
        }
    }

    /// The last step of a return. `ranges`: bounds for x, y, z on the step. `speed` > 0 is a lower bound of x' on the step.
    fn arrive(&self, c: &Step, ranges: [Range; 3], speed: f64, new: Errors, time: f64, h: f64) -> Return {
        let (p, n) = (self.p, self.n);
        let [x, y, z] = ranges;
        let u1 = ulp(p);
        let one = Integer::from(1) << p;
        let s = self.zero_of_x(&c.a[0]);
        let w: Vec<Integer> = c.a.iter().map(|v| self.eval_at(v, &s)).collect();
        let horner = 2.0 * (n as f64 + 2.0) * u1;

        // The point w is not exactly on {x = 0}. `ex` bounds |x| there, and `dt` the time to the true crossing.
        let ex = (upper(&w[0], p) + new.point + horner) * UP;
        let dt = ex / speed * UP;
        // bounds for |y'| and |z'| on the step
        let fy = (x.mag() + y.mag() / 5.0) * UP;
        let fz = (0.2 + z.mag() * (5.7 + x.mag())) * UP;
        let error = (new.point + horner + dt * fy.max(fz)) * UP;

        // The derivative of the return map is v - f v_x / x'. Here f = (x', y', z') at w.
        let mut f_x = Integer::from(&w[1] + &w[2]);
        f_x.neg_assign();
        let mut f_y = w[1].clone();
        f_y /= 5;
        f_y += &w[0];
        let mut f_z = Integer::from(&w[2] * &w[0]);
        shift_right(&mut f_z, p);
        let mut t = Integer::from(&w[2] * 57u32);
        t /= 10;
        f_z -= t;
        let mut fifth = one;
        fifth /= 5;
        f_z += fifth;
        let mut vectors = vec![];
        for b in 1..w.len() / 3 {
            let mut r = Integer::from(&w[3 * b] << p);
            r /= &f_x;
            let mut a1 = Integer::from(&f_y * &r);
            shift_right(&mut a1, p);
            let mut a2 = Integer::from(&f_z * &r);
            shift_right(&mut a2, p);
            vectors.push([Integer::from(&w[3 * b + 1] - &a1), Integer::from(&w[3 * b + 2] - &a2)]);
        }

        // Error of the vectors. On the step |v| <= size and |v'| <= 30 size. The product rule needs
        // size/speed * error * (5.8 + 2k), where k = max(|y'|,|z'|)/speed, 5.8 is a Lipschitz constant of f at the section, where
        // |x| + |z| < 0.1, and 2 is one of x'. The bound that is used is 4 size/speed * (1+k) * (error + 30 dt).
        let k = fy.max(fz) / speed;
        assert!(upper(&w[0], p) + upper(&w[2], p) + 2.0 * error < 0.1, "z at the section");
        assert!(2f64.max(x.mag() + 5.7 + z.mag()) < 30.0, "|v'| <= 30 |v|");
        assert!(error * (5.8 + 2.0 * k) * 1.001 <= 4.0 * (1.0 + k) * (error + dt * 30.0), "error of the projection");
        let ev = (new.vector + horner + dt * 30.0 * new.size) * UP;
        let ev = (ev * (1.0 + k)
            + new.size * (2.0 * (error + dt * 30.0) * (1.0 + k) / speed) * 2.0
            + 8.0 * (1.0 + k) * u1 * (1.0 + new.size))
            * UP
            * UP;
        Return { y: w[1].clone(), z: w[2].clone(), v: vectors, e: error, ev, time: time + value(&s, p) * h }
    }

    /// Approximate zero in [0,1] of the polynomial x, by Newton's method. The error is measured afterwards.
    fn zero_of_x(&self, x: &[Integer]) -> Integer {
        let p = self.p;
        let one = Integer::from(1) << p;
        let derivative: Vec<Integer> = (1..=self.n).map(|k| Integer::from(&x[k] * (k as u32))).collect();
        let mut s = one.clone();
        s /= 2;
        let mut small = 0;
        for _ in 0..59 {
            let f = self.eval_at(x, &s);
            let d = self.eval_at(&derivative, &s);
            let mut q = Integer::from(&f << p);
            q /= &d;
            s -= &q;
            if s < 0 {
                s.assign(0);
            }
            if s > one {
                s.assign(&one);
            }
            if q.abs() < 16 {
                small += 1;
                if small > 1 {
                    return s;
                }
            }
        }
        panic!("Newton's method does not converge")
    }
}

/// Estimate of the radius of convergence of the solution through (x,y,z), from the Taylor coefficients 45 to 60. Not rigorous.
fn radius(x: f64, y: f64, z: f64) -> f64 {
    let h = 0.125;
    let (mut a, mut b, mut c) = (vec![x], vec![y], vec![z]);
    for k in 0..60 {
        let d = h / (k + 1) as f64;
        let mut s = 0.0;
        for i in 0..=k {
            s += c[i] * a[k - i];
        }
        let new_z = d * (s - 5.7 * c[k] + if k == 0 { 0.2 } else { 0.0 });
        let new_x = -d * (b[k] + c[k]);
        let new_y = d * (a[k] + 0.2 * b[k]);
        a.push(new_x);
        b.push(new_y);
        c.push(new_z);
    }
    let m = (45..=60).map(|k| a[k].abs().max(b[k].abs()).max(c[k].abs()).powf(1.0 / k as f64)).fold(0.0, f64::max);
    h / m
}
