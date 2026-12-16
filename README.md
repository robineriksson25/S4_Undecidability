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
| §3 | [Surgery](S4Undecidability/Surgery.lean) | Generation by differences (3.1), also in homomorphic images, and the central power, from the filling relations, generation and sign condition. No assertion of geometric existence or infinite order. |
| §4 | [Graph](S4Undecidability/Graph.lean) | CRT isolation and both separations of Lemma 4.2 for a system of subgroup images. Collapse once V and P are trivial in the ambient group. The presentation map and embedding branch are open. |
| §5 | [Path](S4Undecidability/Path.lean) | Lemma 5.2 for presented groups, specialized to the five vertices in `lemma_5_2`. The infinite-order branch uses a permutation model rather than the paper's normal-form argument. This does not establish Proposition 5.1. |
| §6 | [Support](S4Undecidability/Support.lean) | Diagonal conjugators, no overlap modulo 179, and the lifting and clearing argument of Proposition 6.2 given the paired coordinates and support conditions. The code basis, construction of translates and decoder remain open. |
| §7 | [Slices](S4Undecidability/Slices.lean) | Arithmetic of doubling, reflection and translation; cancellation given the two families of slice equations. |
| §7 | [Intersection](S4Undecidability/Intersection.lean) | Actual pushout embeddings, intersections and relabeling. The transfer to B assumes a realizing model and agreement on Z; these hypotheses are not yet constructed for Peng's words. |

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
