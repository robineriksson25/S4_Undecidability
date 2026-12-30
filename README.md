# S4_undecidability

Lean 4 investigation of Xuyang Peng, [Topological unrecognizability of the four-sphere](https://hexagonmath.org/2612.02090v1).
The target is **topological homeomorphism** to S⁴ for promised finite PL triangulations.
This is a partial formalization, not a proof or refutation of the main theorem.

- [Proof dependencies, audit questions and Mathlib survey](docs/proof-map.md)
- [ExoticFourSphere reuse and compatibility review](docs/exotic-four-sphere.md)
- [OpenAI sphere recognition: hypotheses and applicability to §8](docs/sphere-recognition.md)

## Machine-checked results

**Lemma 3.1 is proved.** [Lemma31.lean](S4Undecidability/Lemma31.lean)
exports `S4Undecidability.lemma_3_1`. Its only inputs are a natural number
q, primality and 7 ≤ q. The witness is a compact, Hausdorff, second-countable,
path-connected smooth three-manifold without boundary. It carries a chosen
integral fundamental class generating the local homology at every point.
The two generators in [FillingVertex](S4Undecidability/FillingVertex.lean)
belong to the fundamental group of that very space, not just a presentation.
The proof checks infinite order, the central q-th power, ordinary subgroup
generation by the differences in (3.1), and triviality of every image in
which h becomes central.

**Proposition 2.1, topological surgery step.** For the six factors used in §8,
[FramedSurgery](S4Undecidability/FramedSurgery.lean) starts with a compact
Hausdorff connected sum, disjoint open tube embeddings S¹ × B³, and the
prescribed conjugacy classes of the actual core loops up to reversal.
It constructs the replacement space and proves compactness, Hausdorff
separation, path connectivity, a four-dimensional Euclidean atlas, the
group in (2.1), χ = −10 before and χ = 2 after surgery, and integral
homology of S⁴. No post-surgery chart or boundary class is an input.
[Representatives](S4Undecidability/Representatives.lean) turns every surgery
word into a continuous circle map and proves that unbased homotopy preserves
the required class. [ConnectedSum](S4Undecidability/ConnectedSum.lean)
constructs the fixed initial manifold, with no geometric assumptions.
[SmoothSum](S4Undecidability/SmoothSum.lean) equips that same space with a
smooth atlas by choosing smooth ball charts and checking the reversed
radial transitions.

**Smooth realization, conditional on one-circle framing.**
[SmoothRealization](S4Undecidability/SmoothRealization.lean) needs only
an individually smoothly framed representative in each free homotopy
class on this fixed sum. The representatives need not initially be disjoint.
[AvoidCircles](S4Undecidability/AvoidCircles.lean) projects the earlier
circles into the transverse three-ball. Their images have Hausdorff
dimension at most one, so a parallel copy of the new circle misses them.
[SmoothReplacement](S4Undecidability/SmoothReplacement.lean) checks that
shrinking preserves smooth frames and that the replacement has smooth
chart changes across each punctured tube.

**Removing self-intersections.** [SeparateLoop](S4Undecidability/SeparateLoop.lean)
weakens the geometric input further: each free homotopy class need only
have a representative with a local product map near its axis, allowed to
overlap itself. For a circle phase z, perturb the axis by
a + Re(z)b + Im(z)c, with a, b, c in ℝ³. A collision fixes two of these
vectors once we know a tube point, an inverse branch and the third vector.
The [exceptional sets](S4Undecidability/PerturbParameters.lean) are therefore
countably many smooth images of subsets of ℝ⁷ in ℝ⁹. Choosing a small
parameter outside them makes the axis injective. Compactness then gives a
product neighborhood. Constructing the local product maps and implementing
effective triangulation remain open.

| Paper | Lean | Scope |
|---|---|---|
| §2 | [Summand](S4Undecidability/Summand.lean) | Fundamental group of S¹ × Y, via arbitrary positive circle period and winding number. |
| §2 | [ChooseBalls](S4Undecidability/ChooseBalls.lean), [BallCaps](S4Undecidability/BallCaps.lean), [DependentStar](S4Undecidability/DependentStar.lean), [JoinBalls](S4Undecidability/JoinBalls.lean) | Remove six points from S⁴ and one from each product. Glue the punctured balls by reversing the radius. The closed half-necks cover the sum, and smaller closed subballs give Hausdorff separation. |
| §2 | [SurgeryPolar](S4Undecidability/SurgeryPolar.lean), [Exterior](S4Undecidability/Exterior.lean), [CutPaste](S4Undecidability/CutPaste.lean) | Removing the disjoint cores leaves a path-connected open set. Glue in B² × S² along the common punctured models using the same radial coordinate. |
| §2 | [FramedCovers](S4Undecidability/FramedCovers.lean), [CoreLoop](S4Undecidability/CoreLoop.lean), [ClosedReplacement](S4Undecidability/ClosedReplacement.lean) | Construct both covers, identify the killed class with the old core, and prove compactness and separation by trimming the tubes. Second countability is inherited from the input. |
| §2 | [Gluing](S4Undecidability/Gluing.lean), [Pieces](S4Undecidability/Pieces.lean) | Using [OpenAI's van Kampen theorem](vendor/OpenAIMath/README.md), compute π₁ from connected-sum and surgery covers with specified local groups and boundary data. Existence of these geometric covers is not proved. |
| §2 | [Eliminate](S4Undecidability/Eliminate.lean), [KillLoop](S4Undecidability/KillLoop.lean) | Eliminate all six circle generators by mutually inverse maps. A binary pushout with trivial side is a quotient even for noninjective overlap maps. |
| §2 | [Homology](S4Undecidability/Homology.lean) | Perfectness kills the abelianization for every output. Given χ = 2, endpoint and duality identifications, finite generation and the H₁ comparison, all middle homology vanishes, including torsion. |
| §2 | [FourHomology](S4Undecidability/FourHomology.lean) | Prove the integral homology and orientation criterion for closed path-connected topological four-manifolds with perfect π₁ and rational Euler characteristic two. No comparison or duality hypotheses. Use rational homology plus coefficients modulo every positive integer to rule out torsion. |
| §2 | [CircleEuler](S4Undecidability/CircleEuler.lean), [SphereEuler](S4Undecidability/SphereEuler.lean), [SurgeryEuler](S4Undecidability/SurgeryEuler.lean) | Compute Euler characteristics by open covers. A finite disjoint family of circle surgeries adds twice its cardinality; the exterior need not come with a finite CW model. |
| §§2, 8 | [CertifiedHomology](S4Undecidability/CertifiedHomology.lean), [Algebraic](Algebraic.lean) | Strengthen a certificate search with the integral homology promise on its actual outputs, without changing the algorithm or identifying them with the surgery witnesses. |
| §2 | [Spheres](S4Undecidability/Spheres.lean), [Tube](S4Undecidability/Tube.lean) | Simple connectivity of the standard spheres in dimensions ≥ 2. For the model surgery pieces, the boundary map into the old tube is bijective on π₁, the new tube has trivial π₁, and the overlap is cyclic. |
| §2 | [Collar](S4Undecidability/Collar.lean), [Puncture](S4Undecidability/Puncture.lean) | Open tube and collar versions; capping a punctured piece preserves π₁. The connected sum and surgery calculation now needs charts, the three-manifold group identifications, and the attaching classes, not an assumed π₁ calculation for the exterior. |
| §2 | [IsoCert](S4Undecidability/IsoCert.lean) | A pair of word substitutions, lists of signed conjugates proving the relators, and generator round trips are necessary and sufficient for presentation isomorphism. Proposed proofs can be checked by free reduction. |
| §3 | [Dehn](S4Undecidability/Dehn.lean), [Pants](S4Undecidability/Pants.lean), [Solid](S4Undecidability/Solid.lean) | Derive the seven-relator presentation given the surface group, open filling charts and identification of the three meridian slopes. The map to each solid torus has precisely the cyclic meridian kernel. |
| §3 | [Attaching](S4Undecidability/Attaching.lean) | Explicit torus homeomorphisms of determinant −1, primitive slopes, and the winding numbers of each meridian image. The group calculation assumes the charts implement the peripheral coordinate rule, up to conjugacy and orientation. |
| §3 | [Seams](S4Undecidability/Seams.lean) | For a two-patch cover with simply connected patches and three connected overlaps, compute the marked free basis, prove the boundary product relation and apply the result to the filling calculation. Construction of the patches and matching the actual cuffs are not assumed proved. |
| §3 | [Plane](S4Undecidability/Plane.lean) | Construct the twice-punctured plane, its two contractible slit patches, and the three open seam strips. Compute its marked fundamental group; verify the sign of the circle coordinate in the product chart. |
| §3 | [Cuffs](S4Undecidability/Cuffs.lean), [Polar](S4Undecidability/Polar.lean), [Oriented](S4Undecidability/Oriented.lean) | Construct three disjoint annular ends and parametrize their circles. The induced maps send winding n to the n-th power of k, l, or (kl)⁻¹, with the outer end oriented clockwise. |
| §3 | [EndChart](S4Undecidability/EndChart.lean), [Peripheral](S4Undecidability/Peripheral.lean), [Transport](S4Undecidability/Transport.lean), [Filling](S4Undecidability/Filling.lean) | Construct the three collar transitions. Prove the peripheral rule for all torus loops and derive the filling group from the pointwise transitions, with arbitrary cover basepoints and access paths. |
| §3 | [OpenStar](S4Undecidability/OpenStar.lean), [FilledSpace](S4Undecidability/FilledSpace.lean) | Glue three open solid tori to the punctured plane times a circle. Construct the cover and charts and compute π₁ for every prime q ≥ 7, with no geometric hypotheses. |
| §3 | [CompactFilling](S4Undecidability/CompactFilling.lean), [SeparatedFilling](S4Undecidability/SeparatedFilling.lean) | A truncated central region and three smaller solid tori give a compact cover. Radial equations separate core points from the center. |
| §3 | [ManifoldFilling](S4Undecidability/ManifoldFilling.lean), [SmoothOverlap](S4Undecidability/SmoothOverlap.lean) | Construct the atlas over ℝ × ℝ × ℝ. Check smoothness of all chart changes in both directions using local logarithms, polar coordinates and the inverse integral matrices. |
| §3 | [PerfectH1](S4Undecidability/PerfectH1.lean), [Monodromy](S4Undecidability/Monodromy.lean), [IntegralStalk](S4Undecidability/IntegralStalk.lean), [PerfectDuality](S4Undecidability/PerfectDuality.lean) | Compute ordinary integral singular homology: ℤ in degrees 0 and 3, zero otherwise. Perfectness kills the action on local primitives, first on slopes and then on translations. This replaces simple connectivity in the [OpenAI homology argument](vendor/OpenAIMath/README.md). |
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

**Algebraic entry point:** [Algebraic.lean](Algebraic.lean) proves
`Algebraic.alternative` and `Algebraic.no_recognizer` without any remaining
hypotheses. On the fixed 24-letter alphabet, every generated presentation is
perfect and is trivial exactly for trivial source words. A single finitely
presented group K with unsolvable word problem embeds in every negative case.
No partial algorithm can decide triviality even when required to halt and be
correct only on perfect presentations. This result is **not** yet about manifolds.

The [source interface](S4Undecidability/Source.lean) separates two inputs:

- `Source.ThreeNine` is proved from the [Kegel–Li–Ren source](vendor/AdianRabin/README.md)
  by importing the actual host construction, not the challenge statements.
  The two signed-word predicates agree by definition.
- `Family.Orders` follows from [Action.orders](S4Undecidability/Action.lean).
  The distinguished elements have infinite order for all six filling groups.
  Integer-indexed copies of the cut projective line give an ordered lift;
  we do not need to assume a homeomorphism of that order with the real line.

**Proof detail:** In the attachment induction we take the centralizer of the
current vertex intersected with the kernel of its character instead of the
generated subgroup (4.5). This larger subgroup contains the required elements
and meets the cyclic group trivially. Characters for vertices not yet attached
still extend. The last attachment uses projections of the embedded K × ℤ instead.

**Combined statement:** `Reduction.small_presentation` applies to any fixed finite
presentation on a Primcodable alphabet with at most 21 generators plus relators.
No seven-generator limit is needed for the permutation proof of Lemma 6.1.
The three-generator, nine-relator input meets the bound even with repeated
relator slots. The geometric realization and recognition pipeline remain open.

## What remains for sphere recognition

[Certificate.lean](S4Undecidability/Certificate.lean) and the `Recognition`
namespace in [Algebraic.lean](Algebraic.lean) give conditional forms of
Theorems 1.2 and 1.1 for the standard unit sphere in ℝ⁵. The search uses
the least certificate after composing the verifier with the presentation
algorithm. Thus the search must terminate only on the constructed family.
The empty input gives a simply connected output; classifying that one output
also proves that the target is simply connected. This supplies the reverse
direction of the recognition criterion without an additional sphere theorem.

The following are **hypotheses, not implemented constructions**:

1. Instantiate the code type, realization and promise with finite PL complexes
   triangulating closed connected oriented integral homology four-spheres.
   Supply a computable certificate checker and extractor. Prove that a certificate
   exists for each six-factor presentation, and that every accepted certificate
   yields a promised space with the correct fundamental group. This includes
   finding a locally framed, possibly self-intersecting representative of
   an arbitrary circle map on the constructed sum, up to free homotopy.
   On the PL side we need triangulation, link certification, comparison of
   simplicial and singular Euler characteristics, and uniform computability
   on codes for the presentation-isomorphism checker. The finite-type
   Decidable instance in IsoCert is not by itself such a proof.
2. Show that each simply connected promised output is homeomorphic to S⁴.
   The [OpenAI results](docs/sphere-recognition.md) offer a route for smooth
   representatives; matching those hypotheses to the actual search outputs
   and checking the imported proof are still open.

Corollary 1.3, concerning other fixed four-manifolds, is a separate step.

## Verification

Use the pinned Lean and Mathlib releases. In a fresh checkout, run
`lake exe cache get` before building. The default build includes the core library and the external source bridge.

```sh
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints transitive axiom dependencies of milestone results;
expect only standard Lean principles (propext, Classical.choice, Quot.sound) or a subset.
The hypotheses in each theorem's type still matter. No proof placeholders or project
axioms are intended. For a single module use e.g. `lake build S4Undecidability.Path`.
