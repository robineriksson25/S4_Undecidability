# S4_undecidability

Lean 4 investigation of Xuyang Peng, [Topological unrecognizability of the four-sphere](https://hexagonmath.org/2612.02090v1).
The target is **topological homeomorphism** to S⁴ for promised finite PL triangulations.
This is a partial formalization, not a proof or refutation of the main theorem.

- [Proof dependencies, audit questions and Mathlib survey](docs/proof-map.md)
- [ExoticFourSphere reuse and compatibility review](docs/exotic-four-sphere.md)

## Machine-checked results

| Paper | Lean | Scope |
|---|---|---|
| §2 | [Summand](S4Undecidability/Summand.lean) | Fundamental group of S¹ × Y, via arbitrary positive circle period and winding number. Not connected sum or surgery yet. |
| §3 | [Surgery](S4Undecidability/Surgery.lean) | Generation by differences (3.1), also in homomorphic images, and the central power, from the filling relations, generation and sign condition. See the lift argument below. |
| §3 | [Lift](S4Undecidability/Lift.lean) | The seven-relator presentation, integral corrections, parity, and infinite orders of h and f conditional on the specified lift data. The geometric action and manifold are not constructed. |
| §4 | [Graph](S4Undecidability/Graph.lean) | CRT isolation and both separations of Lemma 4.2 for a system of subgroup images. Collapse once V and P are trivial in the ambient group. The presentation map and embedding branch are open. |
| §5 | [Path](S4Undecidability/Path.lean) | Lemma 5.2 for presented groups, specialized to the five vertices in `lemma_5_2`. The infinite-order branch uses a permutation model rather than the paper's normal-form argument. This does not establish Proposition 5.1. |
| §6 | [Support](S4Undecidability/Support.lean) | Diagonal conjugators, no overlap modulo 179, and the lifting and clearing argument of Proposition 6.2 given the paired coordinates and support conditions. See also the code basis below. |
| §6 | [Fresh](S4Undecidability/Fresh.lean), [Placement](S4Undecidability/Placement.lean), [Code](S4Undecidability/Code.lean) | Equation (6.2), the finite table including empty positions, and Lemma 6.1 by a permutation decoder, for arbitrary positive run lengths. |
| §7 | [Slices](S4Undecidability/Slices.lean) | Arithmetic of doubling, reflection and translation; cancellation given the two families of slice equations. |
| §7 | [Affine](S4Undecidability/Affine.lean), [Factors](S4Undecidability/Factors.lean) | Lemma 7.1: derive cross-factor commutations and agreement on the full orbit subgroup from the three relators. |
| §7 | [Intersection](S4Undecidability/Intersection.lean) | Actual pushout embeddings, intersections and relabeling. The transfer to B still requires a realizing model. |

## Verification

Use the pinned Lean and Mathlib releases. In a fresh checkout, run
`lake exe cache get` before building. The default target is the proof library.

```sh
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints transitive axiom dependencies of milestone results;
expect only standard Lean principles (propext, Classical.choice, Quot.sound) or a subset.
The hypotheses in each theorem's type still matter. No proof placeholders or project
axioms are intended. For a single module use e.g. `lake build S4Undecidability.Path`.
