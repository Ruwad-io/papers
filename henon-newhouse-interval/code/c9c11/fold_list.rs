// The list of folds: 63,181 thin bands that contain every possible fold of a leaf at a healthy point.
//
// METHOD. The part |x|<=.12 of the zone Z is covered by bands. A band is dropped if its past leaves the covering, if
// its slope is larger than 1/4, or if D does not vanish on it; otherwise it is tightened around the possible zeros of
// D and cut, until its thickness is at most hmax. The computation is in engine.rs (cover_folds). All programs for
// (C4) to (C11) build the same list again when they start.
//
// USAGE.  fold_list table.bin hmax threads output     used: hmax=3e-17
// OUTPUT. Number of bands, "undecided 0", quantiles of the half-lengths and of the uncertainties of the slope and of
// sigma. The file contains one band per line: x, y, slope, half-length, half-thickness, ends of the interval of sigma.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
mod engine;
use engine::*;
/// builds the list and prints the quantiles
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let hm: f64 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let mo = Mo { t: &t, c: consts() };
    let td = std::time::Instant::now();
    let (v, n, ind) = cover_folds(&mo, hm, nf);
    let mx = |f: &dyn Fn(&(S, Fe, I)) -> f64| v.iter().map(|z| f(z)).fold(0f64, f64::max);
    println!(
        "h<={hm:.1e}: {} bands examined, {} bands kept, {} \
undecided, time {:.1} s; r<={:.1e} slope to {:.1e} K to \
{:.1e} sigma to {:.1e} |m|<={:.4} |x|<={:.4}",
        n,
        v.len(),
        ind,
        td.elapsed().as_secs_f64(),
        mx(&|z| z.0.r),
        mx(&|z| z.1.m.w()),
        mx(&|z| z.1.k.w()),
        mx(&|z| z.2.w()),
        mx(&|z| z.1.m.mag()),
        mx(&|z| z.0.x.h.abs())
    );
    for (name, f) in [("r", 0usize), ("slope", 1), ("sigma", 2)] {
        let mut q: Vec<f64> = v.iter().map(|z| [z.0.r, z.1.m.w(), z.2.w()][f]).collect();
        q.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let l = q.len() - 1;
        println!(
            "   {name}: quantiles 10/50/90/99/100 = {:.1e} {:.1e} \
{:.1e} {:.1e} {:.1e}",
            q[l / 10],
            q[l / 2],
            q[l * 9 / 10],
            q[l * 99 / 100],
            q[l]
        )
    }
    let mut s = String::new();
    for (b, _, _) in &v {
        s += &format!("{:e} {:e} {:e} {:e} {:e} {:e} {:e}\n", b.x.h, b.x.l, b.y.h, b.y.l, b.m, b.r, b.h);
    }
    std::fs::write(&a[4], s).unwrap();
}
