# S4_undecidability

Lean 4 investigation of Xuyang Peng, [Topological unrecognizability of the four-sphere](https://hexagonmath.org/2612.02090v1).
The target is **topological homeomorphism** to S⁴ for promised finite PL triangulations.
This is a partial formalization, not a proof or refutation of the main theorem.

- [Proof dependencies, audit questions and Mathlib survey](docs/proof-map.md)
- [ExoticFourSphere reuse and compatibility review](docs/exotic-four-sphere.md)
- [OpenAI sphere recognition: hypotheses and applicability to §8](docs/sphere-recognition.md)

## Machine-checked results

| Paper | Lean | Scope |
|---|---|---|
| §2 | [Summand](S4Undecidability/Summand.lean) | Fundamental group of S¹ × Y, via arbitrary positive circle period and winding number. Not connected sum or surgery yet. |
| §3 | [Surgery](S4Undecidability/Surgery.lean) | Generation by differences (3.1), also in homomorphic images, and the central power, from the filling relations, generation and sign condition. See the lift argument below. |
| §3 | [Lift](S4Undecidability/Lift.lean) | The seven-relator presentation, integral corrections, parity, and infinite orders of h and f conditional on the specified lift data. The next row discharges the lift hypothesis. |
| §3 | [Triangle](S4Undecidability/Triangle.lean), [Projective](S4Undecidability/Projective.lean), [Cyclic](S4Undecidability/Cyclic.lean), [Unwrap](S4Undecidability/Unwrap.lean), [Action](S4Undecidability/Action.lean) | Matrix periods, projective action, cyclic order, ordered lifts and infinite order for all primes q ≥ 7. The geometric realization as π₁ of a smooth homology three-sphere is separate. |
| §4 | [Graph](S4Undecidability/Graph.lean) | CRT isolation and both separations of Lemma 4.2 for a system of subgroup images. Collapse once V and P are trivial in the ambient group. The path instance below supplies the presentation map. |
| §§4, 8 | [PathSystem](S4Undecidability/PathSystem.lean), [Six](S4Undecidability/Six.lean), [Presentation](S4Undecidability/Presentation.lean) | Explicit six-factor presentation, computable relator list from signed source words, induced map K → G(V), and collapse of G(V) on trivial source words. |
| §4.3 | [Characters](S4Undecidability/Characters.lean), [Attach](S4Undecidability/Attach.lean) | Initial characters, and the one-step amalgam with injective maps and character extension. |
| §4.3 | [Tower](S4Undecidability/Tower.lean), [Last](S4Undecidability/Last.lean), [SixModel](S4Undecidability/SixModel.lean) | Theorem 4.1(ii) for the path, using the six order facts proved in §3. The iterated amalgam preserves K. |
| §5 | [Path](S4Undecidability/Path.lean) | Lemma 5.2 for presented groups, specialized to the five vertices in `lemma_5_2`. The infinite-order branch uses a permutation model rather than the paper's normal-form argument. See the combined reduction below. |
| §6 | [Support](S4Undecidability/Support.lean) | Diagonal conjugators, no overlap modulo 179, and the lifting and clearing argument of Proposition 6.2 given the paired coordinates and support conditions. See also the code basis below. |
| §6 | [Fresh](S4Undecidability/Fresh.lean), [Placement](S4Undecidability/Placement.lean), [Code](S4Undecidability/Code.lean) | Equation (6.2), the finite table including empty positions, and Lemma 6.1 by a permutation decoder, for arbitrary positive run lengths. |
| §6 | [Direction](S4Undecidability/Direction.lean), [Packing](S4Undecidability/Packing.lean), [Orbit](S4Undecidability/Orbit.lean) | Proposition 6.2 in both directions: membership in the actual affine orbit subgroup is equivalent to triviality in the input presentation. |
| §7 | [Slices](S4Undecidability/Slices.lean) | Arithmetic of doubling, reflection and translation; cancellation given the two families of slice equations. |
| §7 | [Affine](S4Undecidability/Affine.lean), [Factors](S4Undecidability/Factors.lean) | Lemma 7.1: derive cross-factor commutations and agreement on the full orbit subgroup from the three relators. |
| §7 | [Intersection](S4Undecidability/Intersection.lean) | Actual pushout embeddings, intersections and relabeling. See the concrete model below. |
| §7 | [Symmetry](S4Undecidability/Symmetry.lean), [Model](S4Undecidability/Model.lean), [Three](S4Undecidability/Three.lean), [Exponents](S4Undecidability/Exponents.lean) | The five-fold amalgam action, the semidirect model, the presentation of B, and the commutator-subgroup condition. |
| §§5–8 | [Reduction](S4Undecidability/Reduction.lean), [WordMap](S4Undecidability/WordMap.lean) | Both parts of Lemma 7.2; computable reductions on signed lists to B and K; triviality versus infinite order in K. |

**Entry point:** [Source.algebraic_alternative](S4Undecidability/Source.lean)
packages the fixed finitely presented K, both unsolvable word problems, and the
computable family with its two branches. It uses two named inputs:

- `Source.ThreeNine`: a presentation on three generators with nine relator slots
  and unsolvable word problem. We checked the equivalence of this input with the
  [Kegel–Li–Ren statement](https://github.com/32805433/Adian-Rabin/blob/fb4a401e8fbdba36e7b35c11fde2baa15592e185/GroupUndecidability.lean#L6)
  by typechecking both directions against the
  [signed-list definitions](https://github.com/32805433/Adian-Rabin/blob/fb4a401e8fbdba36e7b35c11fde2baa15592e185/Challenge.lean#L5)
  alone, without importing their challenge placeholders. Their proof (Lean 4.33.0)
  has not been ported or replayed in this project.
- `Family.Orders`: the distinguished element in each of the six explicit filling
  groups has infinite order. [Action.orders](S4Undecidability/Action.lean) proves this without extra hypotheses. We use the lexicographic order on integer-indexed copies of the cut projective line. This avoids assuming a homeomorphism with the real line; only the order properties are needed.

**Six-factor result:** [Family](S4Undecidability/Family.lean) and
[Promise](S4Undecidability/Promise.lean) give a computable family of presentations
on 24 available letters. Every output is perfect, unconditionally. With the six order facts proved, triviality of the output is equivalent to
triviality of the input word, and the same K embeds in every negative case.
Given a small source presentation with unsolvable word problem, even a partial
algorithm promised only perfect presentations cannot decide their triviality.
`Family.transfer` isolates the additional requirements for a topological target;
it does not construct a triangulation.

**Proof detail:** In the attachment induction we take the centralizer of the
current vertex intersected with the kernel of its character instead of the
generated subgroup (4.5). This larger subgroup contains the required elements
and meets the cyclic group trivially. Characters for vertices not yet attached
still extend. The last attachment uses projections of the embedded K × ℤ instead.

**Combined statement:** `Reduction.small_presentation` applies to any fixed finite
presentation on a Primcodable alphabet with at most 21 generators plus relators.
No seven-generator limit is needed for the permutation proof of Lemma 6.1.
This gives the reduction in Proposition 5.1, not the existence of the undecidable
source. That input and the geometric
realization and recognition pipeline remain open.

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
