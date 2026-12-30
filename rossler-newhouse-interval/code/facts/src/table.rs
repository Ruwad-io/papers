//! The table of cells: enclosures of the return map and of its derivatives on 15 360 rectangles that cover the tube.
use crate::*;

/// The rectangle Q = {y in `y`, |u| <= ETA}. All enclosures hold on the whole rectangle, except `center_*`, which hold at the
/// point (ym, 0).
///
/// Notation: P = (Y,U), a = Y_y, b = Y_u, alpha = U_y, beta = U_u; `y_yy` is the second derivative of Y with respect to y twice,
/// and so on.
#[derive(Clone, Debug)]
pub struct Cell {
    pub y: I,
    pub ym: f64,
    /// Y on Q
    pub image_y: I,
    /// bound for |U| on Q
    pub image_u: f64,
    pub a: I,
    pub b: I,
    pub alpha: I,
    pub beta: I,
    pub y_yy: I,
    pub y_yu: I,
    pub y_uu: I,
    pub u_yy: I,
    pub u_yu: I,
    pub u_uu: I,
    /// ln det DP
    pub ln_det: I,
    /// derivative of Y with respect to the parameter c
    pub y_c: I,
    /// derivative of U with respect to c
    pub u_c: I,
    /// Y at the center (ym, 0)
    pub center_y: I,
    /// a at the center (ym, 0)
    pub center_a: I,
}

impl Cell {
    /// The factor A = a + b mu for all slopes |mu| <= MU.
    pub fn factor(&self) -> I {
        self.a + self.b * sym(MU)
    }
    /// Lower bound for |A| in the cone.
    pub fn min_factor(&self) -> f64 {
        self.factor().mig()
    }
    /// Bound for |D^2 Y(v,v)| for v = (1, mu), |mu| <= MU.
    pub fn second_y(&self) -> f64 {
        (self.y_yy.abs() + self.y_yu.abs() * (2.0 * MU) + self.y_uu.abs() * (MU * MU)).r
    }
    /// Bound for |D^2 U(v,v)| for v = (1, mu), |mu| <= MU.
    pub fn second_u(&self) -> f64 {
        (self.u_yy.abs() + self.u_yu.abs() * (2.0 * MU) + self.u_uu.abs() * (MU * MU)).r
    }
    /// D^2 Y(v,v) = Y_yy + 2 mu Y_yu + mu^2 Y_uu for v = (1, mu), |mu| <= MU.
    pub fn bend(&self) -> I {
        self.y_yy + self.y_yu * sym(2.0 * MU) + self.y_uu * sym(MU * MU)
    }
    /// The number kappa of the article: `bend` + b k for all curvatures |k| <= `k`.
    pub fn kappa(&self, k: f64) -> I {
        self.bend() + self.b * sym(k)
    }
    /// Y on {y in s, |u| <= e}, where s is a part of this cell: Taylor formula of order 2 at the center.
    pub fn image_of(&self, s: I, e: f64) -> I {
        let h = s - self.ym;
        self.center_y + self.center_a * h + self.y_yy * h.sq() * 0.5 + self.b * sym(e)
    }
    /// The factor A in the cone over {y in s, |u| <= ETA}, where s is a part of this cell: mean value theorem at the center.
    pub fn factor_on(&self, s: I) -> I {
        let h = s - self.ym;
        self.center_a + self.y_yy * h + (self.y_yu + self.y_uu) * sym(ETA) + self.b * sym(MU)
    }
}

pub struct Table {
    pub cells: Vec<Cell>,
}

/// Reads the ten files DIR/part_0.txt to part_9.txt. Each line has the index of the cell, its left end and `n` numbers.
/// Stops if a line is incomplete, if a cell is missing or occurs twice, or if a cell has the wrong left end.
fn read(dir: &str, n: usize) -> Vec<Vec<f64>> {
    let mut v: Vec<Vec<f64>> = vec![vec![]; NC];
    for part in 0..10 {
        let path = format!("{}/part_{}.txt", dir, part);
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {}", path, e));
        for line in text.lines() {
            let t: Vec<&str> = line.split_whitespace().collect();
            assert!(t.len() == n + 2, "bad line {}", line);
            let i: usize = t[0].parse().unwrap();
            assert!(v[i].is_empty(), "cell {} twice", i);
            v[i] = t[1..].iter().map(|s| s.parse().unwrap()).collect();
            assert!((v[i][0] - (Y0 + i as f64 * WC)).abs() < 1e-14, "cell {}: wrong left end", i);
        }
    }
    for (i, x) in v.iter().enumerate() {
        assert!(!x.is_empty(), "cell {} missing", i);
        assert!(x.iter().all(|x| x.is_finite()), "cell {}: not a number", i);
        assert!(x[1..].chunks(2).all(|p| p[0] <= p[1]), "cell {}: empty interval", i);
    }
    v
}

impl Table {
    /// `cells_dir`: output of the program `cells`, 13 intervals per cell. `det_dir`: output of `det`, 9 intervals per cell.
    pub fn load(cells_dir: &str, det_dir: &str) -> Table {
        let p = read(cells_dir, 26);
        let q = read(det_dir, 18);
        // interval number k of a line; one more unit in the last place pays for the conversion to 17 decimal digits
        let get = |v: &Vec<f64>, k: usize| I { l: dn(v[1 + 2 * k]), r: up(v[2 + 2 * k]) };
        let cells = (0..NC)
            .map(|i| {
                let v = &p[i];
                let x = &q[i];
                let yl = v[0];
                let y = I { l: yl, r: Y0 + (i + 1) as f64 * WC + 1e-14 };
                let ym = yl + WC / 2.0;
                let h = sym(WC / 2.0 + 1e-14);
                let e = sym(ETA);
                // file of `cells`: Y U a b alpha beta Y_yy Y_yu Y_uu U_yy U_yu U_uu T
                let (y_yy, y_yu, y_uu) = (get(v, 6), get(v, 7), get(v, 8));
                let (u_yy, u_yu, u_uu) = (get(v, 9), get(v, 10), get(v, 11));
                // file of `det`: ln det, Y_c, U_c on the cell; Y, U, a, b, alpha, beta at the center.
                // Each quantity is the intersection of the direct enclosure and of the mean value form at the center.
                let a = get(v, 2).meet(get(x, 5) + y_yy * h + y_yu * e);
                let b = get(v, 3).meet(get(x, 6) + y_yu * h + y_uu * e);
                let alpha = get(v, 4).meet(get(x, 7) + u_yy * h + u_yu * e);
                let beta = get(v, 5).meet(get(x, 8) + u_yu * h + u_uu * e);
                let image_y = get(v, 0).meet(get(x, 3) + a * h + b * e);
                Cell {
                    y,
                    ym,
                    image_y,
                    image_u: get(v, 1).mag(),
                    a,
                    b,
                    alpha,
                    beta,
                    y_yy,
                    y_yu,
                    y_uu,
                    u_yy,
                    u_yu,
                    u_uu,
                    ln_det: get(x, 0),
                    y_c: get(x, 1),
                    u_c: get(x, 2),
                    center_y: get(x, 3),
                    center_a: get(x, 5),
                }
            })
            .collect();
        Table { cells }
    }

    /// Largest value of f on the cells.
    pub fn sup(&self, f: impl Fn(&Cell) -> f64) -> f64 {
        self.cells.iter().map(f).fold(f64::MIN, f64::max)
    }

    /// Smallest value of f on the cells.
    pub fn inf(&self, f: impl Fn(&Cell) -> f64) -> f64 {
        self.cells.iter().map(f).fold(f64::MAX, f64::min)
    }

    /// Index of a cell that contains y, up to the rounding error of the quotient (clamped to the table).
    pub fn index(&self, y: f64) -> usize {
        (((y - Y0) / WC).floor().max(0.0) as usize).min(NC - 1)
    }

    /// The cells that meet s. The neighbours are tested too, because of the rounding in `index`.
    pub fn meeting(&self, s: I) -> std::ops::RangeInclusive<usize> {
        assert!(s.l >= Y0 && s.r <= YR, "outside the tube: {:?}", s);
        let mut i = self.index(s.l);
        let mut j = self.index(s.r);
        if i > 0 && self.cells[i - 1].y.r >= s.l {
            i -= 1;
        }
        if j + 1 < NC && self.cells[j + 1].y.l <= s.r {
            j += 1;
        }
        i..=j
    }

    /// Hull of the enclosures f over the cells that meet s.
    pub fn over(&self, s: I, f: impl Fn(&Cell) -> I) -> I {
        self.meeting(s)
            .map(|i| &self.cells[i])
            .filter(|c| c.y.hits(s))
            .map(f)
            .reduce(|x, v| x.hull(v))
            .expect("no cell")
    }

    /// Y on {y in s, |u| <= e}.
    pub fn image(&self, s: I, e: f64) -> I {
        self.over(s, |c| c.image_of(c.y.meet(s), e).meet(c.image_y))
    }

    /// Hull of the abscissas y in the cell c for which Y(y,u) can be in s for some |u| <= ETA, in steps of 1/64 of the cell.
    /// `keep` selects the pieces that are considered.
    pub fn preimage_in(&self, c: &Cell, s: I, keep: impl Fn(I) -> bool) -> Option<I> {
        if !c.image_y.hits(s) {
            return None;
        }
        let end = |k: usize| c.y.l + (c.y.r - c.y.l) * k as f64 / 64.0;
        (0..64)
            .map(|k| iv(end(k), end(k + 1).min(c.y.r)))
            .filter(|&q| keep(q) && c.image_of(q, ETA).hits(s))
            .reduce(|x, q| x.hull(q))
    }

    /// True if P maps the two ends of s x [-ETA, ETA] to the two sides of the target t: every curve in the tube over s is then
    /// mapped to a curve that crosses {y in t} completely.
    pub fn crosses(&self, s: I, t: I) -> bool {
        let u = self.image(pt(s.l), ETA);
        let v = self.image(pt(s.r), ETA);
        u.r < t.l && v.l > t.r || v.r < t.l && u.l > t.r
    }
}
