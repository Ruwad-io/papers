# Contents

**35 papers.** Titles link to the PDF. Back to the [README](README.md).

**[Rigorous traps for parity formulas in the analog SAT solver of Ercsey-Ravasz and Toroczkai](analog-sat-trap/paper/main.pdf)**

An analog solver that replaces search by a flow can get stuck: open sets of starting points send every spin to zero.

`satisfiability` · [Folder](analog-sat-trap/) · [10.5281/zenodo.25458765](https://doi.org/10.5281/zenodo.25458765)

**[Isolating blocks by linear programming, with a periodic orbit of the Lorenz system](automatic-isolating-blocks/paper/main.pdf)**

The faces of an isolating block are computed by linear programs over Bernstein coefficients; a Lefschetz criterion turns a loop of isolating segments into a periodic orbit. Lorenz at r = 18: four polynomial faces (degrees 3, 3, 4, 4) and three planar slices; two blocks that move with r extend the orbit to every r in [17.5, 19.5].

`chaos` · [Folder](automatic-isolating-blocks/) · [10.5281/zenodo.25458171](https://doi.org/10.5281/zenodo.25458171)

**[Satisfiability on the lines of F<sub>p</sub><sup>k</sup> is governed by the cap-set exponent](complete-instances/paper/main.pdf)**

Satisfiability with one clause on every line of 𝔽<sub>p</sub><sup>k</sup> is NP-complete, and the exponent of our algorithm is optimal under a weak exponential-time hypothesis.

`satisfiability` · [Folder](complete-instances/) · [10.5281/zenodo.25458092](https://doi.org/10.5281/zenodo.25458092)

**[An effective Bautin theorem: an explicit radius for the local cyclicity of quadratic foci](effective-bautin/paper/main.pdf)**

Bautin’s theorem with an explicit radius: at most three limit cycles of a quadratic focus meet the disc |z| ≤ 1/(360K).

`limit-cycles` · [Folder](effective-bautin/) · [10.5281/zenodo.25458755](https://doi.org/10.5281/zenodo.25458755)

**[Gradient descent that neither converges nor diverges: a trapping region and hyperbolic chaos, with computer-assisted proofs](gradient-descent-chaos/paper/main.pdf)**

Full-batch gradient descent on a quadratic-activation network trained on two nonorthogonal examples: for α ∈ [1, 6/5] and cosine c ∈ [0.30, 0.37], a rank-one invariant set with entropy above 0.2509 per update, read through the loss threshold 0.445; an explicit forward-invariant region from which almost every start neither diverges nor converges; and, for every α ∈ [0.95, 0.96] and c ∈ [0.30, 0.37], a rank-two horseshoe whose orbits are uniformly hyperbolic in the Gram coordinates (cone conditions, 3871 witnesses). Certificates checked by four Rust programs. No positive Lyapunov exponent is proved for typical orbits.

`learning-dynamics` `chaos` · [Folder](gradient-descent-chaos/) · [10.5281/zenodo.25507618](https://doi.org/10.5281/zenodo.25507618)

**[A branched tree model for the classical Hénon map](henon-branched-tree/paper/main.pdf)**

At the classical parameters a = 1.4, b = 0.3, the one-dimensional model of the Hénon map given by an ergodic measure can be taken to be a dendrite with a branch point for every ergodic measure of entropy above ½ log 2, and with at least five for a natural family of measures. For b = 0.3 and some a within 10⁻¹⁰⁰ of 1.4 it has infinitely many. The proofs are computer-assisted; the topological part of the last step is checked in Lean.

`chaos` · [Folder](henon-branched-tree/) · [10.5281/zenodo.25602505](https://doi.org/10.5281/zenodo.25602505)

**[The classical Hénon parameter lies inside a Newhouse interval](henon-newhouse-interval/paper/main.pdf)**

The parameter a = 7/5, b = 3/10 of Hénon lies in the interior of a Newhouse interval: near it, homoclinic tangencies are dense, sinks exist for an open and dense set of parameters, and infinitely many sinks coexist for a residual set. Computer-assisted proof (interval arithmetic), with a part of the arguments checked in Lean 4. It does not decide whether the classical attractor is chaotic.

`certificates` `chaos` · [Folder](henon-newhouse-interval/) · [10.5281/zenodo.25791176](https://doi.org/10.5281/zenodo.25791176)

**[Certified bounds on invariant averages from noisy samples: an exact minimax law](invariant-averages-minimax/paper/main.pdf)**

For a known system observed through noisy point values of an unknown Lipschitz observable, the worst loss of a certified lower bound on the minimum invariant average is an explicit transport quantity. On a cyclic section with arbitrary transverse dynamics, the adaptive minimax loss is exactly the covering radius plus twice the noise plus a phase penalty plus a transverse penalty, which vanishes beyond the least slope of a Lipschitz Lyapunov function.

`averages` `certificates` · [Folder](invariant-averages-minimax/) · [10.5281/zenodo.25507133](https://doi.org/10.5281/zenodo.25507133)

**[Explicit basins of attraction for lossy networks of grid-forming inverters](inverter-network-basins/paper/main.pdf)**

For droop-controlled grid-forming inverters on lossy lines of any topology, with fixed voltages, a synchronous state whose coupling angles are at most α &lt; π/2 attracts every state whose angle spread, corrected by the filtered frequencies, is below π − 2α, under one condition that each inverter checks alone. The spread can only shrink. Extensions cover voltage dynamics, fault clearing times and current limiters, with certificates for standard test networks of up to 13,634 buses.

`power-grids` · [Folder](inverter-network-basins/) · [10.5281/zenodo.25577968](https://doi.org/10.5281/zenodo.25577968)

**[Max-Cut and Ising ground states near smallest eigenvalue -2: polynomial up to 2.021, NP-hard beyond 2.086](ising-minus-two/paper/main.pdf)**

Ising ground states and Max-Cut are solvable in polynomial time when the smallest adjacency eigenvalue is at least −2, and stay tractable close to it.

`graphs` `optimization` · [Folder](ising-minus-two/) · [10.5281/zenodo.25435833](https://doi.org/10.5281/zenodo.25435833)

**[When is a vector field on a polytope a mass-action system? A three-level classification](kinetic-representations/paper/main.pdf)**

When can a polynomial vector field on a polytope be written as a chemical reaction network? A classification in three levels.

`reaction-networks` · [Folder](kinetic-representations/) · [10.5281/zenodo.25446108](https://doi.org/10.5281/zenodo.25446108)

**[Two players need not take turns: certified cycles of learning in games](learning-cycles/paper/main.pdf)**

A 3 × 3 game with integer payoffs has a stable seven-cycle of best-response and replicator dynamics in which the column player deviates twice in a row, against a conjecture of Biggar and Papadimitriou; exact cone certificates also settle the zero-sum/coordination triangle and give a horseshoe for the Sato–Akiyama–Farmer learning dynamics.

`learning-dynamics` `chaos` · [Folder](learning-cycles/) · [10.5281/zenodo.25458189](https://doi.org/10.5281/zenodo.25458189)

**[The optimal exponent of uniform local covers and finite certificates for time averages](local-covers-time-averages/paper/main.pdf)**

The optimal logarithmic cost per unit of radius reduction for covering images of small balls, on a bounded closed convex subset of a Hilbert space, is given by maximal exterior volume growth. A common graph with O(h<sup>−s</sup>) vertices then bounds time averages from below and yields periodic witnesses; for a periodic Allen–Cahn equation the optimal local exponent is five at zero forcing.

`averages` `certificates` · [Folder](local-covers-time-averages/) · [10.5281/zenodo.25507064](https://doi.org/10.5281/zenodo.25507064)

**[Dimension and entropy in flow time for horseshoes of the Lorenz flow](lorenz-dimension-entropy/paper/main.pdf)**

One computer-assisted horseshoe for the classical Lorenz flow gives a localized subset of the attractor with positive Hausdorff measure in dimension 2 + s, s > 10/269, and topological entropy above 0.57696 per unit of time. The dimension bound is weaker than bounds announced in December 2026, but it is attained on an explicit subset. At r = 18, transient chaos with entropy above 0.296197 per unit time.

`chaos` · [Folder](lorenz-dimension-entropy/) · [10.5281/zenodo.25506573](https://doi.org/10.5281/zenodo.25506573)

**[Tropical circuits for matroids: branch-width decides, but the exponent is quadratic](matroids-branch-width/paper/main.pdf)**

For matroids representable over a finite field, a minor-closed class has tropical circuits of linear size if its branch-width is bounded, and needs 2<sup>Ω(√m)</sup> additions otherwise. The exponent in the branch-width is quadratic: the binary projective geometry of rank r needs 2<sup>2r²/9−O(r)</sup> additions, and 2<sup>r²/2+O(r)</sup> suffice.

`circuit-complexity` · [Folder](matroids-branch-width/) · [10.5281/zenodo.25435978](https://doi.org/10.5281/zenodo.25435978)

**[Monotone real circuits for unique 3-SAT: bounds in the number of variables](monotone-real-sat/paper/main.pdf)**

Telling a 3-CNF with exactly one model from one with none takes monotone real circuits of size 2<sup>Ω(n<sup>3/4</sup>/log n)</sup>.

`circuit-complexity` · [Folder](monotone-real-sat/) · [10.5281/zenodo.25446129](https://doi.org/10.5281/zenodo.25446129)

**[Chaos on a basin boundary in exponential multiplicative weights](multiplicative-weights-chaos/paper/main.pdf)**

For multiplicative weights in every strict 2 × 2 anti-coordination game, the profiles that reach neither pure equilibrium form an increasing curve. For an explicit box of costs and unequal rates, the curve contains a set conjugate to a shift of entropy log ρ, ρ<sup>4</sup> = ρ<sup>3</sup> + 1, of dimension below 1/2; one threshold observation keeps all its entropy.

`learning-dynamics` `chaos` · [Folder](multiplicative-weights-chaos/) · [10.5281/zenodo.25507442](https://doi.org/10.5281/zenodo.25507442)

**[Safety of one softmax attention layer: decidable with one head, undecidable with two](one-layer-attention-safety/paper/main.pdf)**

For transformers with one softmax attention layer, no positional encoding and rational parameters, it is decidable with one head whether the output is positive on every text, and whether it is positive on some text. With two heads the first question is undecidable; with eleven heads the second one is too, and with two or three heads the second one is open. A fixed margin restores decidability for any number of heads. The two-head encoding is checked in Lean.

`undecidability` · [Folder](one-layer-attention-safety/) · [10.5281/zenodo.25586195](https://doi.org/10.5281/zenodo.25586195)

**[How many auxiliary variables does a 3-CNF need to express a long disjunction?](or-in-3cnf/paper/main.pdf)**

Writing x<sub>1</sub> ∨ … ∨ x<sub>n</sub> in 3-CNF needs about √(2n) auxiliary variables, not the textbook n − 3.

`satisfiability` · [Folder](or-in-3cnf/) · [10.5281/zenodo.25435858](https://doi.org/10.5281/zenodo.25435858)

**[Vertex sets with prescribed induced-degree parities: the optimal lower bound 2<sup>n/2</sup>](parity-sets/paper/main.pdf)**

Every graph without isolated vertices has at least 2<sup>n/2</sup> vertex sets with prescribed induced-degree parities, and stars show this is tight.

`graphs` · [Folder](parity-sets/) · [10.5281/zenodo.25435430](https://doi.org/10.5281/zenodo.25435430)

**[Positive multipliers for sums of squares at smooth nonisolated zeros](positive-multipliers/paper/main.pdf)**

For polynomials with a compact smooth real zero set, zero differential and positive transverse Hessian there, the strictly positive multipliers that work for the whole contact class are characterized algebraically. In a fixed ball of ℝ<sup>3</sup>, rational examples whose zeros are three disjoint closed curves have least multiplier degree exactly 2k for every k ≥ 1.

`certificates` · [Folder](positive-multipliers/) · [10.5281/zenodo.25508429](https://doi.org/10.5281/zenodo.25508429)

**[The price of subtraction for the assignment problem](price-of-subtraction/paper/main.pdf)**

For the assignment problem, polynomial-size (max,+,−) circuits exact on 0/1 inputs exist iff the formal degree reaches 2n − n<sup>1−o(1)</sup>; on all real inputs they need degree 3n − n<sup>1−o(1)</sup> (checked in Lean 4). Every such circuit writes f = f<sub>R</sub> − f<sub>Q</sub>, and the subtrahend Q must be complex, while for spanning trees a simple subtrahend works. Merges two earlier papers.

`circuit-complexity` · [Folder](price-of-subtraction/) · [10.5281/zenodo.25506430](https://doi.org/10.5281/zenodo.25506430)

**[Limit cycles in the whole plane near a line of quadratic double centers](quadratic-double-centers/paper/main.pdf)**

The quadratic fields with two centers that are both reversible and of Lotka–Volterra type form a family X<sub>P</sub>, 0 &lt; P &lt; 2. For each, the largest number of limit cycles of a small quadratic perturbation in the whole plane, with multiplicity: 3 for P &lt; 3/2 and 4 for P ≥ 3/2, counting at once the cycles near the centers, in the two period annuli and near the hemicycles at infinity. Which two cycles in one nest can be prescribed with an escaping cycle in the other is decided by an explicit power law, for every P. One inequality is checked by interval arithmetic.

`limit-cycles` · [Folder](quadratic-double-centers/) · [10.5281/zenodo.25534570](https://doi.org/10.5281/zenodo.25534570)

**[Rational periodic sums on products of quadratic repellers](rational-periodic-sums/paper/main.pdf)**

For T(x) = μx(1−x) with rational μ > 4 and a rational polynomial on a finite product of the repeller, an explicit polynomial test gives a dichotomy: either every period sum is the period times the value at zero, or the proportion of rational sums among points of period N decays exponentially, and the scaled sums equidistribute modulo one.

`averages` · [Folder](rational-periodic-sums/) · [10.5281/zenodo.25507169](https://doi.org/10.5281/zenodo.25507169)

**[Certified chaos in a Hořava–Lifshitz Mixmaster universe and around a magnetised black hole](relativistic-chaos/paper/main.pdf)**

Computer-assisted proofs, at explicit parameters, of positive topological entropy in the Bianchi IX cosmology of Hořava–Lifshitz gravity (loops of 2 and 28 returns, freely concatenated) and for a charged particle around a Schwarzschild black hole in Wald's magnetic field (entropy above 0.19321 per return, from a fixed point and a loop of nine returns), by covering relations checked with the CAPD library.

`chaos` · [Folder](relativistic-chaos/) · [10.5281/zenodo.25458201](https://doi.org/10.5281/zenodo.25458201)

**[The classical parameter of the Rössler system lies inside a Newhouse interval](rossler-newhouse-interval/paper/main.pdf)**

The classical parameter c = 5.7 of the Rössler system (a = b = 1/5) lies in the interior of a Newhouse interval: near it, homoclinic tangencies of the periodic orbit that turns once are dense, attracting periodic orbits exist for an open and dense set of parameters, and infinitely many of them coexist for a residual set. Computer-assisted proof (interval arithmetic), with a part of the arguments checked in Lean 4. It does not decide whether the classical attractor is chaotic.

`certificates` `chaos` · [Folder](rossler-newhouse-interval/) · [10.5281/zenodo.25796103](https://doi.org/10.5281/zenodo.25796103)

**[A sextupole provably increases noise-driven beam losses in a four-dimensional Hénon map](sextupole-beam-losses/paper/main.pdf)**

For the four-dimensional Hénon map of accelerator physics with Gaussian noise at every turn, loss probabilities over 10⁸ to 10⁹ turns are bounded rigorously. In one case, with a horizontal collimator, the sextupole increases the losses by at least 31 % after 3.4·10⁸ turns and by at least 26 % after 4·10⁸. The proofs are computer-assisted.

`accelerators` · [Folder](sextupole-beam-losses/) · [10.5281/zenodo.25627474](https://doi.org/10.5281/zenodo.25627474)

**[Six limit cycles and no more in a box of planar cubic vector fields](six-limit-cycles-cubic/paper/main.pdf)**

In explicit coefficient boxes around a rational planar cubic field, every field has at most six limit cycles in the whole plane, counted with multiplicity, and any small multiset of up to six section coordinates is realized with no other cycle. The unperturbed radial family has a unique fold between 1.96443 and 1.96446 × 10<sup>−19</sup>. The 39 computer checks are listed and replayable.

`limit-cycles` · [Folder](six-limit-cycles-cubic/) · [10.5281/zenodo.25508545](https://doi.org/10.5281/zenodo.25508545)

**[Three colours suffice for long proofs of Paris–Harrington instances](three-colour-paris-harrington/paper/main.pdf)**

For any fixed number of colours at least three, the codes of all IΣ<sub>n−2</sub>-proofs of the Paris–Harrington instances of arity n and minimum size n+1 eventually exceed J(F<sub>ε₀</sub>(n−3)), for every function J provably total in Peano arithmetic. This answers a question of Freund. With two colours, proofs in the same fragment can be constructed primitive recursively. The bounds on witnesses, and the bound on codes for one standard proof calculus, are checked in Lean.

`proof-length` · [Folder](three-colour-paris-harrington/) · [10.5281/zenodo.25545501](https://doi.org/10.5281/zenodo.25545501)

**[Global classification of limit cycles in planar three-reaction quadratic mass-action systems](three-reaction-cycles/paper/main.pdf)**

For every planar three-reaction network with at most bimolecular reactants that admits a nondegenerate Hopf bifurcation, the ratio of the first two rates ranges over one bounded open interval of oscillation, with a unique, hyperbolic, attracting cycle; we give the endpoints and the behaviour at each. The networks that fail the test have no cycle, as proved earlier in a public, unrefereed repository (October 2026); our proof is independent.

`limit-cycles` `reaction-networks` · [Folder](three-reaction-cycles/) · [10.5281/zenodo.25506517](https://doi.org/10.5281/zenodo.25506517)

**[Positivity of max-plus automata is undecidable with three states](three-state-max-plus/paper/main.pdf)**

It is undecidable whether a max-plus automaton with three states gives a nonnegative value to every nonempty word, over a fixed alphabet and with all states initial and final; the best earlier bound was 553 states. The sign of the tropical joint spectral radius of finite sets of 3×3 matrices is undecidable, and so is whether the lower spectral radius of a finite set of nonnegative dyadic 3×3 matrices is less than one. These three theorems are checked in Lean.

`undecidability` · [Folder](three-state-max-plus/) · [10.5281/zenodo.25535620](https://doi.org/10.5281/zenodo.25535620)

**[Thresholds for approximating spanning trees and matchings with tropical circuits](tropical-approximation/paper/main.pdf)**

Answers to questions of Jukna and Seiwert: for the minimum spanning tree every constant factor needs 2<sup>Ω(n)</sup> gates and Θ(log n) is the best factor at polynomial size; for the maximum spanning tree factor 2 takes fewer than n² gates and every factor below 2 needs 2<sup>Ω(n)</sup> gates; bipartite perfect matchings within factor r need 2<sup>Θ(n/r²)</sup> gates, up to polynomial factors.

`circuit-complexity` · [Folder](tropical-approximation/) · [10.5281/zenodo.25446040](https://doi.org/10.5281/zenodo.25446040)

**[Spanning trees are exponentially hard for tropical circuits with scalar gates](tropical-spanning-trees/paper/main.pdf)**

Finding the heaviest spanning tree with max, + and positive scalar gates takes exponentially many additions. Hertrich and Stargalla had left this case open.

`circuit-complexity` · [Folder](tropical-spanning-trees/) · [10.5281/zenodo.25435816](https://doi.org/10.5281/zenodo.25435816)

**[Exponential lower bounds for circuits of unions and XOR-sums](xor-union-circuits/paper/main.pdf)**

Circuits that build sets of binary words by unions and XOR-sums need exponential size for permutation matrices and for expanders.

`circuit-complexity` · [Folder](xor-union-circuits/) · [10.5281/zenodo.25446062](https://doi.org/10.5281/zenodo.25446062)

**[A lower bound for topological entropy in classical homogeneous SU(2) Yang–Mills mechanics](yang-mills-chaos/paper/main.pdf)**

For every energy E and coupling g ≠ 0, homogeneous classical SU(2) Yang–Mills mechanics has a compact invariant set with topological entropy at least 0.060185 (2g²E)<sup>1/4</sup>. Nine covering relations are certified by two independent programs, CAPD and dynacert; the bound holds for the record of the electric energy in one direction.

`chaos` · [Folder](yang-mills-chaos/) · [10.5281/zenodo.25508212](https://doi.org/10.5281/zenodo.25508212)
