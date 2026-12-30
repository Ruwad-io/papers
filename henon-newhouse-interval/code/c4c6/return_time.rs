// Fact (C2), last sentence: no return to a passage position in 7 steps or fewer.
//
// STATEMENT. A point of the part |x|<=.12 of Z is at distance >5e-4 from this part at each of the next 7 steps.
//
// METHOD. Only positions are used, neither directions nor vectors. Start: the whole part |x|<=.12 of Z. A box is cut
// as long as it can arrive at a step j<=jmax, down to the width 2e-6.
//
// USAGE.  return_time table.bin [jmax]       used: jmax=7. With jmax=8 arrivals exist (negative test).
// OUTPUT. For each step "no arrival possible", or the number of boxes that are not excluded.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
#[allow(dead_code)]
mod engine;
use engine::*;
/// true if the box, widened by 5e-4, can meet the part |x|<=0.12 of Z
fn touches(t: &T, x: I, y: I) -> bool {
    let (u, v) = (x + sym(5e-4), y + sym(5e-4));
    if u.lo > 0.12 || u.hi < -0.12 {
        return false;
    }
    let u = iv(u.lo.max(-0.12), u.hi.min(0.12));
    let mut z = false;
    let ok = t.for_cells(u, v, |c| z |= c.z);
    !ok || z
}
/// subdivides the start zone step by step
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let jm: usize = a.get(2).map(|s| s.parse().unwrap()).unwrap_or(5);
    let c = consts();
    let (mut n, mut start, mut ind) = (0u64, 0u64, vec![0u64; jm + 1]);
    let mut ex = vec![(0., 0.); jm + 1];
    let (mut ymin, mut ymax) = (9f64, -9f64);
    for (k, p) in t.pos.iter().enumerate() {
        if !t.ce[k].z || p.0 > 0.12 || p.0 + t.h < -0.12 {
            continue;
        }
        start += 1;
        ymin = ymin.min(p.1);
        ymax = ymax.max(p.1 + t.h);
        let mut stack = vec![(p.0, p.1, t.h)];
        while let Some((x0, y0, h)) = stack.pop() {
            n += 1;
            let (mut x, mut y) = (iv(x0, x0 + h), iv(y0, y0 + h));
            for j in 1..=jm {
                (x, y) = f(&c, x, y);
                if t.is_empty(x, y) {
                    break;
                }
                if touches(&t, x, y) {
                    if h > 2e-6 {
                        let g = 0.5 * h;
                        for (u, v) in [(x0, y0), (x0 + g, y0), (x0, y0 + g), (x0 + g, y0 + g)] {
                            stack.push((u, v, g))
                        }
                    } else {
                        ind[j] += 1;
                        ex[j] = (x0, y0)
                    }
                    break;
                }
            }
        }
    }
    println!(
        "start: {start} cells of Z with |x|<=0.12, y in \
[{ymin:.4},{ymax:.4}]; {n} boxes"
    );
    for j in 1..=jm {
        println!(
            "step {j}: {}",
            if ind[j] == 0 {
                "no arrival possible".into()
            } else {
                format!("{} boxes not excluded, for example {:?}", ind[j], ex[j])
            }
        )
    }
}
