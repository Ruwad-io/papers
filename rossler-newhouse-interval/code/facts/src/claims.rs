//! The constants of the article, and what happens when an inequality is not proved.
//!
//! Every number that the article states in the facts (F1) to (F11) is compared with the computed bound by one of the functions
//! `below`, `above` and `holds`. If the comparison fails, the program writes `NOT PROVED`, the name of the statement and the two
//! numbers, and stops with exit code 1. A bound that is not a number also fails.
//!
//! The constants can be changed on the command line, by arguments `name=value` after the others. This is only for the negative
//! tests, which replace a constant by one for which the statement is false.
use std::collections::BTreeMap;

pub struct Claims {
    changed: BTreeMap<String, f64>,
    known: Vec<String>,
}

impl Claims {
    /// `args`: the arguments after the last regular one, each of the form name=value.
    pub fn new(args: &[String]) -> Claims {
        let mut changed = BTreeMap::new();
        for a in args {
            let (name, value) = a.split_once('=').unwrap_or_else(|| panic!("expected name=value: {}", a));
            changed.insert(name.to_string(), value.parse().unwrap_or_else(|_| panic!("not a number: {}", a)));
        }
        Claims { changed, known: vec![] }
    }
    /// The constant `name` of the article, whose value is `value`.
    pub fn get(&mut self, name: &str, value: f64) -> f64 {
        self.known.push(name.to_string());
        *self.changed.get(name).unwrap_or(&value)
    }
    /// Stops if a name on the command line does not exist.
    pub fn finish(&self) {
        for name in self.changed.keys() {
            assert!(self.known.contains(name), "unknown constant {}", name);
        }
    }
}

/// Stops the program because the statement `what` is not proved.
pub fn refuse(what: &str) -> ! {
    eprintln!("NOT PROVED: {}", what);
    std::process::exit(1)
}

pub fn holds(what: &str, condition: bool) {
    if !condition {
        refuse(what)
    }
}

/// Requires found < bound.
pub fn below(what: &str, found: f64, bound: f64) {
    if !(found < bound) {
        refuse(&format!("{}: found {:.6e}, required < {:.6e}", what, found, bound))
    }
}

/// Requires found > bound.
pub fn above(what: &str, found: f64, bound: f64) {
    if !(found > bound) {
        refuse(&format!("{}: found {:.6e}, required > {:.6e}", what, found, bound))
    }
}

/// Requires that [l, r] is in the interior of [bl, br].
pub fn inside(what: &str, l: f64, r: f64, bl: f64, br: f64) {
    if !(l > bl && r < br) {
        refuse(&format!("{}: found [{:.7e}, {:.7e}], required inside ({:.7e}, {:.7e})", what, l, r, bl, br))
    }
}
