// Arc of leaf that starts at a fold c, seen from c. Shared by the programs for (C5) to (C10).
//
// a_j(s) is the derivative of F^j along the leaf in the basis (DF^(j-1)(1,0),(0,1)): dx_j/ds = W_j a_j(s).
// The equation D(c)=0 gives a_j(c)=tail_j, a very small number, and then a_j(s)=tail_j+s*mean(a_j'). No large numbers
// are subtracted, so points at distance 1e-11 from the fold can be followed for about 100 steps.
//
// Base::new     the numbers tail_j of a band
// Base::leaf_arc hull over the whole arc [0,s] at each step
// Base::at_cell  values on the cell [sa,sb] of distances to the fold
// sigc, sigb     two enclosures of sigma(E(F q_j)) on a cell
// tloc           slope of the image of the horizontal along one cell
// follow_cell    continuation for a single cell when the image of the whole arc turns back
//
// ERROR TERMS. Those of engine.rs.

use crate::engine::*;
pub struct Base {
    pub xc: Vec<I>,
    pub tail: Vec<I>,
}
/// hull over the whole [0,s] at step j: x, W, l=(ln W)', a', a'', tau
pub struct Pb {
    pub x: I,
    pub w: I,
    pub l: I,
    pub a: J,
    pub tau: I,
    pub xc: I,
    pub r: I,
}
/// values on the cell [sa,sb]: x, z=s|dx/ds|, slope; data of the table
pub struct Pc {
    pub steep: bool,
    pub x: I,
    pub y: I,
    pub z: I,
    pub mu: I,
    pub arc: Option<(f64, f64)>,
    pub cone_hull: (f64, f64),
    pub zz: bool,
    pub cone: (f64, f64),
    pub is_empty: bool,
}
impl Base {
    /// The numbers tail_j. E(c) is taken outside the cone at the last time n at which the image of the fold is
    /// in cells with a cone, with a margin ec.
    pub fn new(mo: &Mo, b: &S, fe: &Fe) -> Option<Base> {
        let o = mo.follow(b, fe, 0., 0., 100, false, 0.06);
        let c = &mo.c;
        let mut n = 0;
        let mut ec = 0f64;
        for j in (4..o.len()).rev() {
            let z = &o[j];
            if !z.zz && z.arc.is_some() {
                let e = dn(z.tau.lo - z.cone.0).min(dn(z.cone.1 - z.tau.hi));
                if e > 3e-4 {
                    n = j;
                    ec = e;
                    break;
                }
            }
        }
        if n < 12 {
            return None;
        }
        // E chosen at time n outside the cone: a_n=.3 B_n/(W_n (slope(E)-tau_n)), |slope(E)-tau_n|>=ec
        let pw = |i: usize| {
            let mut p = pt(1.);
            for _ in 0..i {
                p = p * (-c.b)
            }
            p
        };
        let m = o.len() - 1;
        let mut tail = vec![pt(0.); m + 1];
        tail[n] = c.b * pw(n - 1) * sym((pt(1.) / pt(ec)).hi) / o[n].w.sq();
        for j in (1..n).rev() {
            tail[j] = tail[j + 1] - c.b * pw(j - 1) / (o[j].w * o[j + 1].w);
        }
        for j in n..m {
            tail[j + 1] = tail[j] + c.b * pw(j - 1) / (o[j].w * o[j + 1].w);
        }
        Some(Base { xc: o[..=m].iter().map(|z| z.x).collect(), tail })
    }
    /// hull over [0,s] of the quantities of Pb, for the steps 0..n
    pub fn leaf_arc(&self, mo: &Mo, fe: &Fe, s: f64, n: usize, jets: bool) -> Vec<Pb> {
        let c = &mo.c;
        let tt = iv(s.min(0.), s.max(0.));
        let kd = fe.k + fe.k1 * tt + sym(k2()) - c.a28;
        let (mut w, mut l1, mut l2) = (pt(1.), Z0, Z0);
        let mut tau = J { v: Z0, d: Z0, e: Z0 };
        let mut bb = J { v: pt(1.), d: Z0, e: Z0 };
        let mut st = J { v: Z0, d: Z0, e: Z0 };
        // (W,W') at the steps j-1 and j: W_{j+1}=.3W_{j-1}-2.8x_jW_j, without loss when W_j is small
        let (mut wp, mut wq) = ((Z0, Z0), (pt(1.), Z0));
        let mut rp = Z0; /* l_j-l_{j-1} */
        let mut out = vec![Pb { x: self.xc[0] + tt, w, l: l1, a: tau, tau: Z0, xc: self.xc[0], r: Z0 }];
        for j in 1..=n.min(self.xc.len() - 1) {
            let ad = kd + c.b * st.d;
            let a = J { v: self.tail[j] + tt * ad, d: ad, e: if jets { fe.k1 + c.b * st.e } else { Z0 } };
            let x = self.xc[j] + tt * (w * self.tail[j]) + tt.sq() * pt(0.5) * (w * ad);
            out.push(Pb { x, w, l: l1, a, tau: tau.v, xc: self.xc[j], r: rp });
            if x.w() > 0.4 {
                out.pop();
                break;
            }
            let x1 = w * a.v;
            let x2 = if jets { w * (l1 * a.v + a.d) } else { Z0 };
            let q =
                J { v: tau.v - c.a28 * x, d: tau.d - c.a28 * x1, e: if jets { tau.e - c.a28 * x2 } else { Z0 } };
            if q.v.mig() == 0. {
                break;
            }
            let u = pt(1.) / q.v;
            let r = q.d * u;
            rp = r;
            let nw = c.b * wp.0 - c.a28 * x * wq.0;
            let nd = c.b * wp.1 - c.a28 * (x1 * wq.0 + x * wq.1);
            w = w * q.v;
            if j > 1 {
                w = match w.meet(nw) {
                    Some(z) => z,
                    None => break,
                }
            }
            l1 = l1 + r;
            if j > 1 && w.mig() > 0. {
                l1 = match l1.meet(nd / w) {
                    Some(z) => z,
                    None => break,
                }
            }
            let dd = match (l1 * w).meet(if j > 1 { nd } else { l1 * w }) {
                Some(z) => z,
                None => break,
            };
            wp = wq;
            wq = (w, dd);
            if jets {
                l2 = l2 + q.e * u - r.sq();
            }
            let wi = pt(1.) / w;
            let iw = J { v: wi, d: -(l1 * wi), e: if jets { (l1.sq() - l2) * wi } else { Z0 } };
            let pr = |a: J, b: J| J {
                v: a.v * b.v,
                d: a.d * b.v + a.v * b.d,
                e: if jets { a.e * b.v + pt(2.) * a.d * b.d + a.v * b.e } else { Z0 },
            };
            let g = pr(bb, iw);
            st = J { v: st.v + g.v, d: st.d + g.d, e: st.e + g.e };
            let ta = J {
                v: c.b * u,
                d: -(c.b * r * u),
                e: if jets { c.b * (pt(2.) * r.sq() - q.e * u) * u } else { Z0 },
            };
            let g = pr(bb, ta);
            bb = J { v: -g.v, d: -g.d, e: -g.e };
            tau = ta;
        }
        out
    }
    /// values on the cell [sa,sb] at step j, and the cones touched by its image
    pub fn at_cell(&self, mo: &Mo, br: &[Pb], sa: f64, sb: f64, j: usize) -> Pc {
        let c = &mo.c;
        let s = iv(sa.min(sb), sa.max(sb));
        let h = &br[j];
        if j == 0 {
            return Pc {
                steep: false,
                x: h.xc + s,
                y: Z0,
                z: s.abs(),
                mu: Z0,
                arc: None,
                cone_hull: (f64::MAX, f64::MIN),
                zz: true,
                cone: (0., 0.),
                is_empty: false,
            };
        }
        let x = h.xc + s * (h.w * self.tail[j]) + s.sq() * pt(0.5) * (h.w * h.a.d);
        let y = c.b * (if j == 1 { h1x(br, self, s, 0) } else { h1x(br, self, s, j - 1) });
        let av = self.tail[j] + s * h.a.d;
        let dx = h.w * av;
        let mut p = pt(1.);
        for _ in 1..j {
            p = p * (-c.b)
        }
        let mu = h.tau + c.b * p / (h.w * dx);
        // |slope|<=1/4 is impossible if dx/ds can vanish and the slope is above 1/4 in absolute value at
        // both ends, with opposite signs
        // B_j=(-.3)^(j-1)/W_j
        let steep = dx.lo <= 0. && dx.hi >= 0. && {
            let k = c.b * p / h.w;
            let g = |e: f64| h.tau + k / pt(e);
            dx.lo < 0. && dx.hi > 0. && {
                let (u, v) = (g(dx.lo), g(dx.hi));
                u.lo > 0.25 && v.hi < -0.25 || u.hi < -0.25 && v.lo > 0.25
            }
        };
        let (mut lo, mut hi, mut z, mut nb) = (f64::MIN, f64::MAX, false, 0);
        let mut cone_hull = (f64::MAX, f64::MIN);
        let ok = mo.t.for_cells(x, y, |q| {
            nb += 1;
            if q.z {
                z = true
            } else {
                lo = lo.max(q.lo);
                hi = hi.min(q.hi);
                cone_hull.0 = cone_hull.0.min(q.lo);
                cone_hull.1 = cone_hull.1.max(q.hi)
            }
        });
        if !ok {
            cone_hull = (f64::MIN, f64::MAX)
        }
        let is_empty = ok && nb == 0 || outside_q(x, y);
        let arc = if ok && !z && nb > 0 && lo < hi && lo * hi != 0. {
            Some(((pt(1.) / pt(lo)).lo, (pt(1.) / pt(hi)).hi))
        } else {
            None
        };
        Pc { steep, x, y, z: s.abs() * dx.abs(), mu, arc, cone_hull, zz: z || !ok, cone: (lo, hi), is_empty }
    }
}
/// enclosure of x_j on the cell, from the values at the fold
fn h1x(br: &[Pb], b: &Base, s: I, j: usize) -> I {
    let h = &br[j];
    if j == 0 {
        return h.xc + s;
    }
    h.xc + s * (h.w * b.tail[j]) + s.sq() * pt(0.5) * (h.w * h.a.d)
}
/// sigma(E(F q_j)) on the cell, by pulling back an arc outside the cones
pub fn sigc(c: &C, o: &[Pc], j: usize) -> Option<I> {
    let mut best: Option<I> = None;
    for n in j + 3..o.len().min(j + 40) {
        if let Some(z) = best {
            if z.w() < 1e-7 {
                break;
            }
        }
        if let Some(mut a) = o[n].arc {
            let mut ok = true;
            let mut g = true;
            for i in (j + 1..n).rev() {
                match pull_back(c, o[i].x, a) {
                    Some(z) => a = z,
                    None => {
                        ok = false;
                        break;
                    }
                }
                if i >= j + 3 && !outside_cones(a, o[i].cone_hull.0, o[i].cone_hull.1) {
                    g = false
                }
            }
            if ok && !g {
                continue;
            }
            if ok && a.0 <= a.1 && best.map(|z| a.1 - a.0 < 0.7 * z.w()).unwrap_or(true) {
                best = Some(iv(a.0, a.1));
            }
        }
    }
    best
}
/// the same direction, by plain iteration of the box (x,y) of the point: used when the hull over
/// [0,s] meets a fold
pub fn sigb(mo: &Mo, x: I, y: I) -> Option<I> {
    let c = &mo.c;
    let mut o: Vec<(I, I, Option<(f64, f64)>)> = vec![(x, y, None)];
    let mut us = vec![(f64::MAX, f64::MIN)];
    let mut best: Option<I> = None;
    for n in 1..=16 {
        let p = o[n - 1];
        let (u, v) = f(c, p.0, p.1);
        if u.w() > 0.15 {
            break;
        }
        let (mut lo, mut hi, mut z, mut nb) = (f64::MIN, f64::MAX, false, 0);
        let mut cone_hull = (f64::MAX, f64::MIN);
        let ok = mo.t.for_cells(u, v, |q| {
            nb += 1;
            if q.z {
                z = true
            } else {
                lo = lo.max(q.lo);
                hi = hi.min(q.hi);
                cone_hull.0 = cone_hull.0.min(q.lo);
                cone_hull.1 = cone_hull.1.max(q.hi)
            }
        });
        if !ok {
            cone_hull = (f64::MIN, f64::MAX)
        }
        us.push(cone_hull);
        let arc = if ok && !z && nb > 0 && lo < hi && lo * hi != 0. {
            Some(((pt(1.) / pt(lo)).lo, (pt(1.) / pt(hi)).hi))
        } else {
            None
        };
        o.push((u, v, arc));
        if n < 3 {
            continue;
        }
        if let Some(mut a) = arc {
            let mut ok = true;
            let mut g = true;
            for i in (1..n).rev() {
                match pull_back(c, o[i].0, a) {
                    Some(z) => a = z,
                    None => {
                        ok = false;
                        break;
                    }
                }
                if i >= 3 && !outside_cones(a, us[i].0, us[i].1) {
                    g = false
                }
            }
            if ok && !g {
                continue;
            }
            if ok && a.0 <= a.1 && best.map(|z| a.1 - a.0 < z.w()).unwrap_or(true) {
                best = Some(iv(a.0, a.1));
            }
        }
    }
    best
}
/// Slope tau_j (image of the horizontal) along this cell only.  When (c,K,s) varies in the cell, the point moves by
/// dX(1,tau_j)+B_j dy1 (0,1), |B_j|=.3^(j-1)/|W_j|; so y-y0 = tau (X-X0) up to (width of tau) x (total variation of
/// X, <=3 widths).
pub fn tloc(c: &C, o: &[Pc], j: usize) -> Option<I> {
    let mut t = Z0;
    for i in 1..j {
        let q = t - c.a28 * o[i].x;
        if q.mig() == 0. {
            return None;
        }
        t = c.b / q
    }
    Some(t)
}
/// Follows a single cell from a step at which x, y, slope and z are well known: used when the image
/// of the whole arc [c,q] turns back.
/// thresholds=(zmin,d0,stop). Ok(steps at which an arrival at |D|<=1.067 d0 can have z<zmin); Err if
/// undecided.
pub fn follow_cell(
    mo: &Mo,
    p: &Pc,
    tl: Option<(I, f64)>,
    n: usize,
    thresholds: (f64, f64, f64),
) -> Result<Vec<usize>, (usize, u8)> {
    let c = &mo.c;
    let (zm, d0, ar) = thresholds;
    let rx = sym(up(0.5 * p.x.w()) + 1e-17);
    let (ry, m0, mu0) = match tl {
        Some((t, e)) => (
            sym(up(up(3. * up(p.x.w() + 1e-17)) * t.w()) + up(e) + 1e-17),
            t.mid(),
            match (t + sym(e)).meet(p.mu) {
                Some(z) => z,
                None => return Ok(vec![]),
            },
        ),
        None => (sym(up(0.5 * p.y.w()) + 1e-17), 0., p.mu),
    };
    let mut cc = (pt(p.x.mid()), pt(p.y.mid()));
    let (mut w, mut v) = ((pt(1.), pt(m0)), (pt(0.), pt(1.)));
    let mut b = (p.x, p.y);
    let mut t = (pt(1.), mu0);
    let mut r = pt(1.);
    let mut hits = vec![];
    let mut before = false;
    for k in 1..=n {
        let x = b.0;
        let g = |a: (I, I)| (a.1 - c.a28 * x * a.0, c.b * a.0);
        let q = if t.0.mig() > 0. { t.1 / t.0 - c.a28 * x } else { iv(-9e9, 9e9) };
        t = g(t);
        r = match (r * q).meet(t.0) {
            Some(z) => z,
            None => return Err((k, 1)),
        };
        t.0 = r;
        w = g(w);
        v = g(v);
        cc = f(c, cc.0, cc.1);
        let d = f(c, b.0, b.1);
        b = match ((cc.0 + w.0 * rx + v.0 * ry).meet(d.0), (cc.1 + w.1 * rx + v.1 * ry).meet(d.1)) {
            (Some(x), Some(y)) => (x, y),
            _ => return Ok(hits),
        };
        if b.0.w() > 0.05 {
            return Err((k, 2));
        }
        let (mut lo, mut hi, mut z, mut nb) = (f64::MIN, f64::MAX, false, 0);
        let ok = mo.t.for_cells(b.0, b.1, |q| {
            nb += 1;
            if q.z {
                z = true
            } else {
                lo = lo.max(q.lo);
                hi = hi.min(q.hi)
            }
        });
        if ok && nb == 0 || outside_q(b.0, b.1) {
            return Ok(hits);
        }
        let zz = z || !ok;
        let zk = p.z * t.0.abs();
        let flat = t.1.mig() <= up(0.25 * t.0.mag());
        let mu = if t.0.mig() > 0. { t.1 / t.0 } else { iv(-9e9, 9e9) };
        if b.0.mig() <= 0.12 && flat {
            let sg = sigb(mo, b.0, b.1);
            if !sg.map(ordinary).unwrap_or(false) {
                let s = sg.unwrap_or(iv(0.27, 0.46));
                let d = (mu - c.b * s.meet(iv(0.27, 0.46)).unwrap_or(s)) / c.a28 - b.0;
                if d.mig() <= d0 * 1.067 && zk.lo < zm {
                    hits.push(k)
                }
                if sg.map(surely_fold).unwrap_or(false)
                    && (d.mag() < ar || d.mag() < 1e-3 && zk.lo * 2.38 >= zm)
                    && mu.mag() <= 0.25
                    && b.0.mag() <= 0.12
                {
                    return Ok(hits);
                }
            }
        }
        let cone = !zz && lo < mu.lo && mu.hi < hi;
        if zk.lo * 1.83 >= zm && (cone || before && b.0.mag() <= 0.2) {
            return Ok(hits);
        }
        before = cone;
    }
    Err((n, 3))
}
