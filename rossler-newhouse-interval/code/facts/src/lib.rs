//! Common part of the programs `graph`, `passages`, `edges` and `thin`, which verify the facts (F1) to (F11) of the article.
//!
//! P is the first return map of the Rössler system x' = -y-z, y' = x+y/5, z' = 1/5+z(x-c), c = 5.7, to {x = 0, x' > 0}. The
//! coordinates on the section are (y,u) with u = z - zeta0(y), and P(y,u) = (Y,U). The tube is
//! T = {Y0 <= y <= YR, |u| <= ETA}. (Decimal constants stand for the nearest binary64 number, here and in the C++ programs.)
//!
//! * `interval`: interval arithmetic with outward rounding, binary64;
//! * `table`: the 15 360 cells of the tube, with the enclosures of P and its derivatives computed by `capd/cells` and `capd/det`;
//! * `orbit`: the 40 critical orbits computed by `orbits/lines`, and the list of words;
//! * `claims`: the comparison of a computed bound with a constant of the article.
pub mod claims;
pub mod interval;
pub mod orbit;
pub mod table;

pub use claims::*;
pub use interval::*;
pub use orbit::*;
pub use table::*;

/// Left end of the tube.
pub const Y0: f64 = -10.58;
/// Right end of the tube.
pub const YR: f64 = -3.08;
/// Half-height of the tube.
pub const ETA: f64 = 1e-7;
/// Width of a cell. The numbers Y0 + i*WC are exact in binary64, so there is no gap between two cells.
pub const WC: f64 = 1.0 / 2048.0;
/// Number of cells: Y0 + NC*WC = YR.
pub const NC: usize = 15360;
/// The number C of the article, approximate abscissa of the folds: the factor A vanishes near y = C.
pub const C: f64 = -6.738713871714;
/// The cone of the article: slopes at most MU.
pub const MU: f64 = 1e-4;
/// Number of words in (F3).
pub const WORDS: usize = 40;

/// The interval |y - C| <= t.
pub fn zone(t: f64) -> I {
    I { l: dn(C - t), r: up(C + t) }
}
