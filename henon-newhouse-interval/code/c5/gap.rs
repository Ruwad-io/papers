// Fact (C5)(2), (3) and (4): distance between a leaf and its prolongation beyond a tip.
//
// STATEMENT. At the same abscissa x, from the image of the point at distance H from the fold to the distance 3.6e-4
// from the tip (or inside the half-hole, options s22 and s31), the program bounds
//   e0=|y_leaf-y_G|,  e1=difference of the slopes,  e2=difference of the second derivatives.
//
// METHOD. At time 1 the leaf is F(c+s)=F(c)+(A(s),.3s) and the prolongation G is F(c)+(u,0). T is the field of the
// slopes of the images of the horizontal lines (T=y' on G), K=y'' along these curves, K3=y''', G=dT/dy, L=dK/dy
// (vertical derivatives). With q=T-2.8x:
//   T'=.3/q, K'=.3(2.8-K)/q^3, K3'=.3(3(2.8-K)^2/q^4-K3/q^3)/q, G'=(2.8-K)/q^2+G/q,
//   L'=(qL-K3)/q^3+3(2.8-K)^2/q^4+3(2.8-K)G/q^3, and everything is 0 at time 1.
// At the point of the leaf: slope=T+th, th=(-.3)^(j-1).3/(W^2 a), y''=K+th G+dth/dx, dth/dx=-th(2W'/W+a'/a)/(W a)
// (derivatives by s). The vertical segment between the two curves, brought back to time i, has the direction (sg_i,1),
// sg_i=1/(.3sg_{i+1}+2.8x_i); at time 1 its height is .3s.
//
// ERROR TERMS. engine.rs and fold_arc.rs; the bounds e0, e1, e2 are the result.
//
// USAGE.  gap table.bin pairs [key=value ...]     pairs: output of c5
//         img=0.3   length of the image, starting from H, or from .3 s1 if H is already too far: (C5)(3)
//         s22=, s31= points inside the half-hole, from s22 up to step 31 and from s31 afterwards
//         end=      last point, instead of H, for s22 and s31: (C5)(4) uses s22=s31=1e-11 and end=2e-8
//         join=     required bound for |2a|. For each point u between s22 and end, the graph of (C5)(4) is the
//                   prolongation plus the polynomial of degree 2 that gives the value and the slope of the leaf at the
//                   point v (s=end) and the value of the leaf at u. |2a| is the second derivative of this polynomial
//         slope=    required bound for e1: a line that begins with NO means that the statement is refused
//         k3=1      prints the variation of y'' along the prolongation
//         h=        half-width used when the file gives 0;  lmin=3.6e-4;  sm=: start at sm*H (negative test)
// OUTPUT. "undecided 0", the three bounds, and one line per step.
#![allow(dead_code, unused_assignments, unused_parens, unused_variables)]
#[path = "../c9c11/engine.rs"]
mod engine;
#[path = "../c9c11/fold_arc.rs"]
mod fold_arc;
use engine::*;
use fold_arc::Base;
/// the graph of (C5)(4): f=leaf-prolongation, v=point s=s1; the graph is prolongation+f(v)+f'(v)(x-v)+a(x-v)^2. It
/// meets the leaf at the point e if 2a is the mean of f'' from v to e with the weight 2(l-x)/l^2, l=distance from v
/// to e. Returns the largest |2a| and the s of its cell. Fields of a cell: s, bound of |f''|, least and largest
/// length of its image
fn graph_through(arcs: &mut Vec<(f64, f64, f64, f64)>) -> (f64, f64) {
    let mut r = (0f64, 0f64);
    arcs.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut xs = vec![0f64];
    for z in arcs.iter() {
        xs.push(dn(xs[xs.len() - 1] + z.2))
    }
    for n in 0..arcs.len() {
        let k = if n == 0 {
            arcs[0].1
        } else {
            let l0 = xs[n];
            let mut k = 0f64;
            let mut rr = arcs[n].3;
            for i in (0..n).rev() {
                rr = up(rr + arcs[i].3);
                k = up(k + up(up(up(2. * arcs[i].3) / l0) * up(up(rr / l0) * arcs[i].1)))
            }
            let u = up(arcs[n].3 / l0);
            up(k + up(up(u * u) * arcs[n].1))
        };
        if k > r.0 {
            r = (k, arcs[n].0)
        }
    }
    r
}
/// treats each line of the file: enclosure of the prolongation, then of the distance to the leaf
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = read_table(&a[1]);
    let mut sm = 1f64;
    let mut lmin = 3.6e-4f64;
    let mut hh = 0f64;
    let (mut s22, mut s31) = (0f64, 0f64);
    let mut im = 0f64;
    let (mut vk, mut km) = (false, 0f64);
    let mut end_s = 0f64;
    let mut longest = 0f64;
    let mut slope_max = 9f64;
    let mut join_max = 0f64;
    let mut join = 0f64;
    let mut at_join = (0usize, 0f64, 0f64);
    for m in a.iter().skip(3) {
        let (k, v) = m.split_once('=').unwrap();
        let v: f64 = v.parse().unwrap();
        match k {
            "h" => hh = v,
            "lmin" => lmin = v,
            "sm" => sm = v,
            "s22" => s22 = v,
            "s31" => s31 = v,
            "img" => im = v,
            "k3" => vk = v > 0.,
            "end" => end_s = v,
            "slope" => slope_max = v,
            "join" => join_max = v,
            _ => panic!(),
        }
        println!("parameter changed: {m}")
    }
    // img: least length of the image, from the start to the end; start: the largest end
    let c = consts();
    let mo = Mo { t: &t, c };
    let c = &mo.c;
    let b3 = c.b;
    let mut mx = [0f64; 5];
    let mut worst: Vec<(f64, usize, f64, f64, f64, f64, f64, f64)> = vec![];
    let (mut n, mut ko, mut cell, mut slope, mut short) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut gm = 0f64;
    let mut wmin = 9e99f64;
    let (mut img, mut start) = (9e99f64, 0f64);
    for l in std::fs::read_to_string(&a[2]).unwrap().lines() {
        let v: Vec<f64> = l.split_whitespace().map(|z| z.parse().unwrap()).collect();
        n += 1;
        let s = S { x: D2 { h: v[1], l: v[2] }, y: D2 { h: v[3], l: v[4] }, m: v[5], r: v[6], h: v[7] };
        let fe = Fe { m: iv(v[8], v[9]), k: iv(v[10], v[11]), k1: sym(0.25) };
        let base = if s22 > 0. { Base::new(&mo, &s, &fe) } else { None };
        let (sd, j, w0, h) =
            (v[12], v[13] as usize, v[18].abs().min(v[19].abs()), if hh > 0. { hh } else { v[22] });
        wmin = wmin.min(w0);
        let s1 = if end_s > 0. {
            end_s
        } else if s22 > 0. {
            h * 1.0001
        } else {
            (lmin / (1.3 * w0)).sqrt() * 1.02
        };
        let mut p = vec![];
        let mut e = if s22 > 0. {
            if j <= 31 {
                s22
            } else {
                s31
            }
        } else if im > 0. {
            h.min(im * s1)
        } else {
            h * sm
        };
        if join_max > 0. {
            let mut z1 = s1;
            while z1 > e {
                let z0 = (z1 / 1.02).max(e);
                p.push((z0, z1));
                z1 = z0
            }
        } else {
            while e < s1 {
                p.push((e, e * 1.1));
                e *= 1.1
            }
        }
        let mut arcs: Vec<(f64, f64, f64, f64)> = vec![];
        let (mut e0, mut e1, mut e2) = (0f64, 0f64, 0f64);
        let mut ok = true;
        let (mut li, mut bo) = (0f64, 0f64);
        let mut ls = 0f64;
        // xo: abscissas at the steps 0..j; W, dx/ds, (ln W)', a'/a, tau at step j.  Far from the fold:
        // direct computation; in the half-hole: start at the exact fold (fold_arc.rs)
        while let Some((sa, sb)) = p.pop() {
            cell += 1;
            let (x, y) = (sd * sa, sd * sb);
            let rec: Option<(Vec<I>, I, I, I, I, I)> = if s22 > 0. {
                base.as_ref().and_then(|ba| {
                    let br = ba.leaf_arc(&mo, &fe, y, j, false);
                    if br.len() <= j {
                        return None;
                    }
                    let h = &br[j];
                    let sc = iv(x.min(y), x.max(y));
                    let av = ba.tail[j] + sc * h.a.d;
                    if av.mig() == 0. {
                        return None;
                    }
                    Some((
                        (0..=j).map(|i| ba.at_cell(&mo, &br, x, y, i).x).collect(),
                        h.w,
                        h.w * av,
                        h.l,
                        h.a.d / av,
                        h.tau,
                    ))
                })
            } else {
                let o = mo.follow(&s, &fe, x.min(y), x.max(y), j, true, 0.05);
                if o.len() > j && o[j].dx.mig() > 0. {
                    let f = &o[j];
                    Some((o.iter().map(|z| z.x).collect(), f.w, f.dx, f.l, f.a.d / f.a.v, f.tau))
                } else {
                    None
                }
            };
            // points of the half-hole: where the slope is certainly larger than 1/4 there is neither a passage
            // nor a stop.  slope = tau +- .3^j/(W dx/ds)
            // a stop needs start/stop <=5900 (C6), so |dx/ds| >= 1/(5900 x 1.031)
            if s22 > 0. {
                if let Some(z) = &rec {
                    if end_s == 0. && z.2.mag() < 1.644e-4 {
                        short += 1;
                        continue;
                    }
                    let mut b = 1f64;
                    for _ in 0..j {
                        b = dn(b * dn(0.3))
                    }
                    if dn(b / up(z.1.mag() * z.2.mag())) - z.5.mag() > 0.2501 {
                        slope += 1;
                        continue;
                    }
                }
            }
            let mut r: Option<(f64, f64, f64)> = None;
            // horizontal width d_i of the segment: fixed point
            if let Some((xo, fw, fdx, fl, fa, _)) = &rec {
                let mut d = vec![0f64; j + 1];
                for i in 1..=j {
                    d[i] = 3. * sb * 0.3f64.powi(i as i32)
                }
                // direction of the segment at time i: (sg,1) or, if it is almost horizontal, (1,tg)
                for _ in 0..12 {
                    let mut m0 = 0f64;
                    let bx = |i: usize| xo[i] + sym(d[i]);
                    let mut sg = vec![(Z0, true); j + 1];
                    let mut good = true;
                    for i in (1..j).rev() {
                        let x28 = c.a28 * bx(i);
                        let (n, m) = match sg[i + 1] {
                            (z, true) => (pt(1.), c.b * z + x28),
                            (z, false) => (z, c.b + x28 * z),
                        };
                        sg[i] = if m.mig() >= 0.05 * n.mag() {
                            (n / m, true)
                        } else if n.mig() > 0. {
                            (m / n, false)
                        } else {
                            good = false;
                            break;
                        }
                    }
                    if !good || !sg[1].1 {
                        break;
                    }
                    let mut m = (c.b * pt(sb)).hi;
                    let mut all = true;
                    let mut nd = d.clone();
                    for i in 1..=j {
                        let e = match sg[i] {
                            (z, true) => up(z.mag() * m),
                            _ => {
                                let h = nd[i - 1].min(d[i - 1]);
                                up(up(up(2.8000000000000003 * bx(i - 1).mag()) * h) + up(m0.max(0.)))
                            }
                        };
                        if e > d[i] {
                            all = false
                        }
                        nd[i] = up(1.3 * e) + 1e-300;
                        m0 = m;
                        m = up(0.30000000000000004 * e)
                    }
                    if !all {
                        d = nd;
                        continue;
                    }
                    let (mut tt, mut k, mut k3, mut g, mut ll, mut w) = (Z0, Z0, Z0, Z0, Z0, pt(1.));
                    for i in 1..j {
                        let q = tt - c.a28 * bx(i);
                        if q.mig() == 0. {
                            good = false;
                            break;
                        }
                        let u = pt(1.) / q;
                        let u2 = u.sq();
                        let u3 = u2 * u;
                        let z = c.a28 - k;
                        let z2 = z.sq();
                        let (nk, nk3, ng, nl) = (
                            c.b * z * u3,
                            c.b * (pt(3.) * z2 * u2.sq() - k3 * u3) * u,
                            z * u2 + g * u,
                            (q * ll - k3) * u3 + pt(3.) * z2 * u2.sq() + pt(3.) * z * g * u3,
                        );
                        tt = c.b * u;
                        k = nk;
                        k3 = nk3;
                        g = ng;
                        ll = nl;
                        w = w * q
                    }
                    if !good || w.mig() == 0. {
                        break;
                    }
                    let mut pb = 1f64;
                    for _ in 0..j {
                        pb = up(pb * b3.hi)
                    }
                    let del = up(up(pb * sb) / w.mig());
                    let th = up(pb / dn(fw.mig() * fdx.mig()));
                    let dth = up(th * ((pt(2.) * *fl).abs() + fa.abs()).hi / fdx.mig());
                    gm = gm.max(g.mag());
                    km = km.max(k3.mag());
                    r = Some((
                        del,
                        up(th + up(g.mag() * del)),
                        up(up(dth + up(th * g.mag())) + up(ll.mag() * del)),
                    ));
                    break;
                }
            }
            match r {
                Some(z) => {
                    if let Some(q) = &rec {
                        li = dn(li + dn(dn(sb - sa) * q.2.mig()));
                        arcs.push((sa, z.2, dn(dn(sb - sa) * q.2.mig()), up(up(sb - sa) * q.2.mag())));
                        ls = up(ls + up(up(sb - sa) * q.2.mag()))
                    }
                    bo = bo.max(sb);
                    e0 = e0.max(z.0);
                    e1 = e1.max(z.1);
                    e2 = e2.max(z.2)
                }
                None => {
                    if sb / sa > 1.0001 {
                        let m = (sa * sb).sqrt();
                        p.push((sa, m));
                        p.push((m, sb))
                    } else {
                        ok = false;
                        println!("undecided step {j} x {:e} s {sa:e} {sb:e} followed {}", v[1], rec.is_some());
                        break;
                    }
                }
            }
        }
        if !ok {
            ko += 1;
            continue;
        }
        longest = longest.max(ls);
        if join_max > 0. {
            let k = graph_through(&mut arcs);
            if k.0 > join {
                join = k.0;
                at_join = (j, v[1], k.1)
            }
        }
        img = img.min(li);
        start = start.max(bo);
        mx[0] = mx[0].max(e0);
        mx[1] = mx[1].max(e1);
        mx[2] = mx[2].max(e2);
        mx[3] = mx[3].max(s1);
        worst.push((e2, j, v[1], w0, e0, e1, s1, h));
    }
    println!(
        "(C5) distance leaf - prolongation: {n} pieces, {cell} \
cells, undecided {ko}; |W| >= {wmin:.3e}; s up to \
{:.3e}; |dT/dy| <= {gm:.3e}",
        mx[3]
    );
    if end_s > 0. {
        println!(
            "length of the image of the cells: from {img:.3e} to \
{longest:.3e}"
        )
    }
    if s22 > 0. {
        println!("cells without a stop: slope >1/4 {slope}, vector <1/6083 {short}")
    }
    println!(
        "vertical distance <= {:.3e}; slopes <= {:.3e}; second \
derivatives <= {:.3e} (available 6.5e-5)",
        mx[0], mx[1], mx[2]
    );
    if slope_max < 9. {
        println!("{}  slopes <= {slope_max:.3e}", if ko == 0 && mx[1] <= slope_max { "yes" } else { "NO " })
    }
    if join_max > 0. {
        println!(
            "{}  graph through v and u: |2a| <= {join:.4e}, step {} \
x {:e} s {:e}; required {join_max:.3e}",
            if ko == 0 && join <= join_max { "yes" } else { "NO " },
            at_join.0,
            at_join.1,
            at_join.2
        )
    }
    if vk {
        println!("derivative of y'' along the prolongation <= {km:.3e}")
    }
    if im > 0. {
        println!(
            "image: the point that starts at s <= {start:.3e} is at \
least at {img:.3e} from the tip, along the leaf"
        )
    }
    worst.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut seen = std::collections::BTreeSet::new();
    for z in &worst {
        if seen.insert(z.1) && seen.len() <= 12 {
            println!(
                "   step {} x {:e} |W| {:.3e} e0 {:.2e} e1 {:.2e} e2 \
{:.2e} s1 {:.2e} H {:e}",
                z.1, z.2, z.3, z.4, z.5, z.0, z.6, z.7
            )
        }
    }
}
