# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. One library, `ThreeStateMaxPlus`, 16 modules. Build with `lake build`, then run
`bash check_axioms.sh`. Labels are those of `paper/main.tex`. The namespaces are `GMachine.Tropical` and `GMachine.Ordinary`.

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 `th:main` | `three_state_not_re`, `no_re_family` (`TropicalThree`) | checked |
| Theorem 1.2 `th:radius` | `radius_family`, `radius_not_re` (`TropicalRadius`) | checked |
| Corollary 1.3 `cor:cons` | `radius_not_re` gives the undecidability of radius >= 0 in item (1) | the rest on paper |
| Proposition 1.4 `prop:sharp` | none | paper |
| Theorem 1.5 `th:lower` | `lower_family`, `lower_not_re` (`OrdinaryThree`), `joint_family`, `joint_not_re` (`OrdinaryJoint`) | checked |
| Lemma 2.2 `lem:machine` | `Machine`, `RegisterLang`, `RegTwo`, `TwoOne`, `Graph`, `TargetGraph` | checked, with minor differences in the compilation |
| Lemma 3.2 `lem:tie`, Proposition 3.3 `prop:score` | `TropicalGate`, `TropicalBlock` | checked |
| Lemma 4.1 `lem:closed`, Proposition 4.2 `prop:all` | replaced in Lean by a comparison of potentials (`TropicalReset`) | paper |
| Proposition 5.1 `prop:prob` | `OrdinaryThree` | checked with 2 in place of 4 |

`joint_family` states that one length L gives both the tropical radius -1/(L+1) and the lower spectral radius 2^(-1/(L+1)).
