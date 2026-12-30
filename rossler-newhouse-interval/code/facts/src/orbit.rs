//! The critical orbits and the list of words.
use crate::*;

/// Table of one critical orbit, written by the program `lines`: the points c_j = P^j(c^) for j = 0, 1, ...
pub struct Orbit {
    /// abscissas y(c_j)
    pub y: Vec<f64>,
    /// bounds for the errors of `y`
    pub y_error: Vec<f64>,
    /// the factors a_j
    pub a: Vec<I>,
    /// first and second coordinate, in (y,z), of the vector V_j, and a bound for the error of both
    pub v: Vec<(f64, f64, f64)>,
    /// the abscissa s_W, at time -7
    pub start: f64,
}

/// Reads one file of `lines`. The columns are: j, y, radius, a_j, radius, V^y, radius, log10 D_j, V^z.
/// Stops if a row is missing or if `lines` has reported that it had to stop early.
/// The factors 1.01 and the terms 1e-15 pay for the conversion of the radii to 4 decimal digits and of y and a_j to binary64.
pub fn read_orbit(path: &str) -> Orbit {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path, e));
    let mut o = Orbit { y: vec![], y_error: vec![], a: vec![], v: vec![], start: 0.0 };
    let mut k = -7i64;
    for row in text.lines() {
        if row.starts_with('#') {
            assert!(!row.contains("STOP"), "{}: the integration has stopped: {}", path, row);
            continue;
        }
        let t: Vec<f64> = row.split_whitespace().map(|x| x.parse().unwrap()).collect();
        assert!(t.len() == 9 && t[0] as i64 == k, "{}: row {} missing", path, k);
        k += 1;
        if t[0] == -7.0 {
            o.start = t[1];
        }
        if t[0] >= 0.0 {
            o.y.push(t[1]);
            o.y_error.push(t[2] * 1.01 + 1e-15 * 8.0);
            let e = t[4] * 1.01 + 1e-15 * t[3].abs();
            o.a.push(iv(t[3] - e, t[3] + e));
            o.v.push((t[5], t[8], t[6]));
        }
    }
    o
}

/// One line of the list of words written by `graph`: the word W and the interval I_W.
pub struct Word {
    pub name: String,
    pub l: f64,
    pub r: f64,
}

/// Reads the list of words. Stops if there are not exactly 40 different words.
pub fn read_words(path: &str) -> Vec<Word> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path, e));
    let words: Vec<Word> = text
        .lines()
        .map(|l| {
            let t: Vec<&str> = l.split_whitespace().collect();
            Word { name: t[0].to_string(), l: t[1].parse().unwrap(), r: t[2].parse().unwrap() }
        })
        .collect();
    let mut names: Vec<&str> = words.iter().map(|w| w.name.as_str()).collect();
    names.sort();
    names.dedup();
    if names.len() != WORDS || words.len() != WORDS {
        refuse(&format!("(F3) list of the {} words: {} words in {}", WORDS, words.len(), path));
    }
    words
}

impl Orbit {
    /// Number of points c_j in the table.
    pub fn len(&self) -> usize {
        self.y.len()
    }
    pub fn is_empty(&self) -> bool {
        self.y.is_empty()
    }
    /// ln D_j for 1 <= j <= len, where D_j is the product of |a_i| for 1 <= i < j. (The entry 0 is not used.)
    pub fn ln_d(&self) -> Vec<I> {
        let mut ln_d = vec![pt(0.0); self.len() + 1];
        for j in 1..self.len() {
            ln_d[j + 1] = ln_d[j] + self.a[j].abs().ln();
        }
        ln_d
    }
}

/// Comparison of an orbit near a critical orbit with this critical orbit (proof of the lemma on passages, main part).
///
/// Let c_j be the critical orbit and x_j the other orbit. The vector at x_j and the vector that defines a_j are in the cone,
/// and |A(x_j) - a_j| <= second_y |y(x_j) - y(c_j)| 1.001 + b (sum of the two slopes) + 1e-13, where the last term is larger than
/// the effect of the small vector V_1 (see the article). `Comparison` holds the constants of this bound.
pub struct Comparison {
    /// bound for |D^2 Y(v,v)| in the cone
    pub second_y: f64,
    /// bound for b
    pub b: f64,
    /// (alpha + beta MU) * 1.05: the slope of an image of a vector of the cone is at most this number divided by |a_j|, since the
    /// factor of the vector is at least |a_j| (1 - 0.04)
    pub slope: f64,
}

impl Comparison {
    pub fn new(t: &Table) -> Comparison {
        Comparison {
            second_y: t.sup(|c| c.second_y()),
            b: t.sup(|c| c.b.mag()),
            slope: (t.sup(|c| c.alpha.mag()) + t.sup(|c| c.beta.mag()) * MU) * 1.05,
        }
    }
    /// Sum of the slopes of the two vectors at age j >= 2.
    pub fn slopes(&self, o: &Orbit, j: usize) -> f64 {
        2.0 * self.slope / o.a[j - 1].mig()
    }
    /// Bound for |ln(A(x_j)/a_j)|, for a displacement of at most `displacement` at age j and a sum of slopes `slopes`.
    pub fn error(&self, o: &Orbit, j: usize, displacement: f64, slopes: f64) -> f64 {
        let x = (self.second_y * displacement * 1.001 + self.b * slopes + 1e-13) / o.a[j].mig();
        below("(F6) relative change of A in one step of a passage", x, 0.04);
        -(1.0 - x).ln() * (1.0 + 1e-14) + 1e-16
    }
}
