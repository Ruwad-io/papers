# Papers

Research papers by Sameh Mohamed (Ruwad, Paris, France) in mathematics, theoretical computer science and mathematical physics, with their sources, programs, data and Lean 4 proofs.

The collection holds 35 papers. 20 of them come with statements checked in Lean and 31 with programs that can be run again. They are preprints and have not been peer reviewed. The README of each paper says what is proved, what is checked by computer and what is checked in Lean.

## Navigating the collection

- The [table below](#papers) leads to each PDF, its folder and its DOI.
- [CONTENTS.md](CONTENTS.md) describes the result of each paper in a few lines.
- [ruwad.io/research](https://ruwad.io/research/) introduces the papers to a general reader, with a figure for each.
- [dynacert](https://github.com/Ruwad-io/dynacert) is the Rust library behind several of the computer-assisted proofs.

Each paper has its own folder, which stands alone:

```
<paper>/
  README.md      summary in plain words, technical summary, how to run the checks
  CITATION.cff   citation
  paper/         main.pdf and its LaTeX source
  code/          programs and certificates cited in the paper
  lean/          Lean 4 project, with its own toolchain and build instructions
```

## Papers

All papers sit side by side in this repository, in alphabetical order. Tags give their subjects: `accelerators`, `averages`, `certificates`, `chaos`, `circuit-complexity`, `graphs`, `learning-dynamics`, `limit-cycles`, `optimization`, `power-grids`, `proof-length`, `reaction-networks`, `satisfiability`, `undecidability`.

| Paper | Tags | Contents | DOI |
|---|---|---|---|
| [Rigorous traps for parity formulas in the analog SAT solver of Ercsey-Ravasz and Toroczkai](analog-sat-trap/paper/main.pdf) | `satisfiability` | [`analog-sat-trap`](analog-sat-trap/)<br>[text](analog-sat-trap/paper/) · [code](analog-sat-trap/code/) | [10.5281/zenodo.25458765](https://doi.org/10.5281/zenodo.25458765) |
| [Isolating blocks by linear programming, with a periodic orbit of the Lorenz system](automatic-isolating-blocks/paper/main.pdf) | `chaos` | [`automatic-isolating-blocks`](automatic-isolating-blocks/)<br>[text](automatic-isolating-blocks/paper/) · [code](automatic-isolating-blocks/code/) | [10.5281/zenodo.25458171](https://doi.org/10.5281/zenodo.25458171) |
| [Satisfiability on the lines of F<sub>p</sub><sup>k</sup> is governed by the cap-set exponent](complete-instances/paper/main.pdf) | `satisfiability` | [`complete-instances`](complete-instances/)<br>[text](complete-instances/paper/) · [code](complete-instances/code/) · [Lean](complete-instances/lean/) | [10.5281/zenodo.25458092](https://doi.org/10.5281/zenodo.25458092) |
| [An effective Bautin theorem: an explicit radius for the local cyclicity of quadratic foci](effective-bautin/paper/main.pdf) | `limit-cycles` | [`effective-bautin`](effective-bautin/)<br>[text](effective-bautin/paper/) · [code](effective-bautin/code/) · [Lean](effective-bautin/lean/) | [10.5281/zenodo.25458755](https://doi.org/10.5281/zenodo.25458755) |
| [Gradient descent that neither converges nor diverges: a trapping region and hyperbolic chaos, with computer-assisted proofs](gradient-descent-chaos/paper/main.pdf) | `learning-dynamics` `chaos` | [`gradient-descent-chaos`](gradient-descent-chaos/)<br>[text](gradient-descent-chaos/paper/) · [code](gradient-descent-chaos/code/) · [Lean](gradient-descent-chaos/lean/) | [10.5281/zenodo.25507618](https://doi.org/10.5281/zenodo.25507618) |
| [A branched tree model for the classical Hénon map](henon-branched-tree/paper/main.pdf) | `chaos` | [`henon-branched-tree`](henon-branched-tree/)<br>[text](henon-branched-tree/paper/) · [code](henon-branched-tree/code/) · [Lean](henon-branched-tree/lean/) | [10.5281/zenodo.25602505](https://doi.org/10.5281/zenodo.25602505) |
| [The classical Hénon parameter lies inside a Newhouse interval](henon-newhouse-interval/paper/main.pdf) | `certificates` `chaos` | [`henon-newhouse-interval`](henon-newhouse-interval/)<br>[text](henon-newhouse-interval/paper/) · [code](henon-newhouse-interval/code/) · [Lean](henon-newhouse-interval/lean/) | [10.5281/zenodo.25791176](https://doi.org/10.5281/zenodo.25791176) |
| [Certified bounds on invariant averages from noisy samples: an exact minimax law](invariant-averages-minimax/paper/main.pdf) | `averages` `certificates` | [`invariant-averages-minimax`](invariant-averages-minimax/)<br>[text](invariant-averages-minimax/paper/) · [code](invariant-averages-minimax/code/) | [10.5281/zenodo.25507133](https://doi.org/10.5281/zenodo.25507133) |
| [Explicit basins of attraction for lossy networks of grid-forming inverters](inverter-network-basins/paper/main.pdf) | `power-grids` | [`inverter-network-basins`](inverter-network-basins/)<br>[text](inverter-network-basins/paper/) · [code](inverter-network-basins/code/) · [Lean](inverter-network-basins/lean/) | [10.5281/zenodo.25577968](https://doi.org/10.5281/zenodo.25577968) |
| [Max-Cut and Ising ground states near smallest eigenvalue -2: polynomial up to 2.021, NP-hard beyond 2.086](ising-minus-two/paper/main.pdf) | `graphs` `optimization` | [`ising-minus-two`](ising-minus-two/)<br>[text](ising-minus-two/paper/) · [code](ising-minus-two/code/) · [Lean](ising-minus-two/lean/) | [10.5281/zenodo.25435833](https://doi.org/10.5281/zenodo.25435833) |
| [When is a vector field on a polytope a mass-action system? A three-level classification](kinetic-representations/paper/main.pdf) | `reaction-networks` | [`kinetic-representations`](kinetic-representations/)<br>[text](kinetic-representations/paper/) · [code](kinetic-representations/code/) · [Lean](kinetic-representations/lean/) | [10.5281/zenodo.25446108](https://doi.org/10.5281/zenodo.25446108) |
| [Two players need not take turns: certified cycles of learning in games](learning-cycles/paper/main.pdf) | `learning-dynamics` `chaos` | [`learning-cycles`](learning-cycles/)<br>[text](learning-cycles/paper/) · [code](learning-cycles/code/) | [10.5281/zenodo.25458189](https://doi.org/10.5281/zenodo.25458189) |
| [The optimal exponent of uniform local covers and finite certificates for time averages](local-covers-time-averages/paper/main.pdf) | `averages` `certificates` | [`local-covers-time-averages`](local-covers-time-averages/)<br>[text](local-covers-time-averages/paper/) | [10.5281/zenodo.25507064](https://doi.org/10.5281/zenodo.25507064) |
| [Dimension and entropy in flow time for horseshoes of the Lorenz flow](lorenz-dimension-entropy/paper/main.pdf) | `chaos` | [`lorenz-dimension-entropy`](lorenz-dimension-entropy/)<br>[text](lorenz-dimension-entropy/paper/) · [code](lorenz-dimension-entropy/code/) | [10.5281/zenodo.25506573](https://doi.org/10.5281/zenodo.25506573) |
| [Tropical circuits for matroids: branch-width decides, but the exponent is quadratic](matroids-branch-width/paper/main.pdf) | `circuit-complexity` | [`matroids-branch-width`](matroids-branch-width/)<br>[text](matroids-branch-width/paper/) · [Lean](matroids-branch-width/lean/) | [10.5281/zenodo.25435978](https://doi.org/10.5281/zenodo.25435978) |
| [Monotone real circuits for unique 3-SAT: bounds in the number of variables](monotone-real-sat/paper/main.pdf) | `circuit-complexity` | [`monotone-real-sat`](monotone-real-sat/)<br>[text](monotone-real-sat/paper/) · [code](monotone-real-sat/code/) · [Lean](monotone-real-sat/lean/) | [10.5281/zenodo.25446129](https://doi.org/10.5281/zenodo.25446129) |
| [Chaos on a basin boundary in exponential multiplicative weights](multiplicative-weights-chaos/paper/main.pdf) | `learning-dynamics` `chaos` | [`multiplicative-weights-chaos`](multiplicative-weights-chaos/)<br>[text](multiplicative-weights-chaos/paper/) · [code](multiplicative-weights-chaos/code/) | [10.5281/zenodo.25507442](https://doi.org/10.5281/zenodo.25507442) |
| [Safety of one softmax attention layer: decidable with one head, undecidable with two](one-layer-attention-safety/paper/main.pdf) | `undecidability` | [`one-layer-attention-safety`](one-layer-attention-safety/)<br>[text](one-layer-attention-safety/paper/) · [code](one-layer-attention-safety/code/) · [Lean](one-layer-attention-safety/lean/) | [10.5281/zenodo.25586195](https://doi.org/10.5281/zenodo.25586195) |
| [How many auxiliary variables does a 3-CNF need to express a long disjunction?](or-in-3cnf/paper/main.pdf) | `satisfiability` | [`or-in-3cnf`](or-in-3cnf/)<br>[text](or-in-3cnf/paper/) · [code](or-in-3cnf/code/) · [Lean](or-in-3cnf/lean/) | [10.5281/zenodo.25435858](https://doi.org/10.5281/zenodo.25435858) |
| [Vertex sets with prescribed induced-degree parities: the optimal lower bound 2<sup>n/2</sup>](parity-sets/paper/main.pdf) | `graphs` | [`parity-sets`](parity-sets/)<br>[text](parity-sets/paper/) · [code](parity-sets/code/) · [Lean](parity-sets/lean/) | [10.5281/zenodo.25435430](https://doi.org/10.5281/zenodo.25435430) |
| [Positive multipliers for sums of squares at smooth nonisolated zeros](positive-multipliers/paper/main.pdf) | `certificates` | [`positive-multipliers`](positive-multipliers/)<br>[text](positive-multipliers/paper/) · [code](positive-multipliers/code/) | [10.5281/zenodo.25508429](https://doi.org/10.5281/zenodo.25508429) |
| [The price of subtraction for the assignment problem](price-of-subtraction/paper/main.pdf) | `circuit-complexity` | [`price-of-subtraction`](price-of-subtraction/)<br>[text](price-of-subtraction/paper/) · [code](price-of-subtraction/code/) · [Lean](price-of-subtraction/lean/) | [10.5281/zenodo.25506430](https://doi.org/10.5281/zenodo.25506430) |
| [Limit cycles in the whole plane near a line of quadratic double centers](quadratic-double-centers/paper/main.pdf) | `limit-cycles` | [`quadratic-double-centers`](quadratic-double-centers/)<br>[text](quadratic-double-centers/paper/) · [code](quadratic-double-centers/code/) | [10.5281/zenodo.25534570](https://doi.org/10.5281/zenodo.25534570) |
| [Rational periodic sums on products of quadratic repellers](rational-periodic-sums/paper/main.pdf) | `averages` | [`rational-periodic-sums`](rational-periodic-sums/)<br>[text](rational-periodic-sums/paper/) | [10.5281/zenodo.25507169](https://doi.org/10.5281/zenodo.25507169) |
| [Certified chaos in a Hořava–Lifshitz Mixmaster universe and around a magnetised black hole](relativistic-chaos/paper/main.pdf) | `chaos` | [`relativistic-chaos`](relativistic-chaos/)<br>[text](relativistic-chaos/paper/) · [code](relativistic-chaos/code/) | [10.5281/zenodo.25458201](https://doi.org/10.5281/zenodo.25458201) |
| [The classical parameter of the Rössler system lies inside a Newhouse interval](rossler-newhouse-interval/paper/main.pdf) | `certificates` `chaos` | [`rossler-newhouse-interval`](rossler-newhouse-interval/)<br>[text](rossler-newhouse-interval/paper/) · [code](rossler-newhouse-interval/code/) · [Lean](rossler-newhouse-interval/lean/) | [10.5281/zenodo.25796103](https://doi.org/10.5281/zenodo.25796103) |
| [A sextupole provably increases noise-driven beam losses in a four-dimensional Hénon map](sextupole-beam-losses/paper/main.pdf) | `accelerators` | [`sextupole-beam-losses`](sextupole-beam-losses/)<br>[text](sextupole-beam-losses/paper/) · [code](sextupole-beam-losses/code/) · [data](sextupole-beam-losses/data/) | [10.5281/zenodo.25627474](https://doi.org/10.5281/zenodo.25627474) |
| [Six limit cycles and no more in a box of planar cubic vector fields](six-limit-cycles-cubic/paper/main.pdf) | `limit-cycles` | [`six-limit-cycles-cubic`](six-limit-cycles-cubic/)<br>[text](six-limit-cycles-cubic/paper/) · [code](six-limit-cycles-cubic/code/) | [10.5281/zenodo.25508545](https://doi.org/10.5281/zenodo.25508545) |
| [Three colours suffice for long proofs of Paris–Harrington instances](three-colour-paris-harrington/paper/main.pdf) | `proof-length` | [`three-colour-paris-harrington`](three-colour-paris-harrington/)<br>[text](three-colour-paris-harrington/paper/) · [code](three-colour-paris-harrington/code/) · [Lean](three-colour-paris-harrington/lean/) | [10.5281/zenodo.25545501](https://doi.org/10.5281/zenodo.25545501) |
| [Global classification of limit cycles in planar three-reaction quadratic mass-action systems](three-reaction-cycles/paper/main.pdf) | `limit-cycles` `reaction-networks` | [`three-reaction-cycles`](three-reaction-cycles/)<br>[text](three-reaction-cycles/paper/) · [code](three-reaction-cycles/code/) | [10.5281/zenodo.25506517](https://doi.org/10.5281/zenodo.25506517) |
| [Positivity of max-plus automata is undecidable with three states](three-state-max-plus/paper/main.pdf) | `undecidability` | [`three-state-max-plus`](three-state-max-plus/)<br>[text](three-state-max-plus/paper/) · [code](three-state-max-plus/code/) · [Lean](three-state-max-plus/lean/) | [10.5281/zenodo.25535620](https://doi.org/10.5281/zenodo.25535620) |
| [Thresholds for approximating spanning trees and matchings with tropical circuits](tropical-approximation/paper/main.pdf) | `circuit-complexity` | [`tropical-approximation`](tropical-approximation/)<br>[text](tropical-approximation/paper/) · [code](tropical-approximation/code/) · [Lean](tropical-approximation/lean/) | [10.5281/zenodo.25446040](https://doi.org/10.5281/zenodo.25446040) |
| [Spanning trees are exponentially hard for tropical circuits with scalar gates](tropical-spanning-trees/paper/main.pdf) | `circuit-complexity` | [`tropical-spanning-trees`](tropical-spanning-trees/)<br>[text](tropical-spanning-trees/paper/) · [Lean](tropical-spanning-trees/lean/) | [10.5281/zenodo.25435816](https://doi.org/10.5281/zenodo.25435816) |
| [Exponential lower bounds for circuits of unions and XOR-sums](xor-union-circuits/paper/main.pdf) | `circuit-complexity` | [`xor-union-circuits`](xor-union-circuits/)<br>[text](xor-union-circuits/paper/) · [code](xor-union-circuits/code/) · [Lean](xor-union-circuits/lean/) | [10.5281/zenodo.25446062](https://doi.org/10.5281/zenodo.25446062) |
| [A lower bound for topological entropy in classical homogeneous SU(2) Yang–Mills mechanics](yang-mills-chaos/paper/main.pdf) | `chaos` | [`yang-mills-chaos`](yang-mills-chaos/)<br>[text](yang-mills-chaos/paper/) · [code](yang-mills-chaos/code/) | [10.5281/zenodo.25508212](https://doi.org/10.5281/zenodo.25508212) |

## Versions and citations

Each DOI above always leads to the latest version of the paper. Published versions stay on Zenodo and are never replaced: a correction is a new version. In this repository, each published version has a tag made of the folder name and the version, such as `parity-sets-v3`.

To cite a paper, use the BibTeX block in its README or its `CITATION.cff`.

## Get one paper only

```bash
git clone --filter=blob:none --sparse https://github.com/Ruwad-io/papers
cd papers && git sparse-checkout set parity-sets
```

## Licence

Code and Lean files: Apache License 2.0 ([LICENSE](LICENSE)). Text and figures of the papers: CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
