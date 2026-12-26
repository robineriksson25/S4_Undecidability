# Sphere recognition: an alternative for Peng §8

**Source review, not a local Lean dependency.** At [openai/math, 231fff3](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean)
the following declarations are in `OAI.GeometricTopology.SphereRecognition`.
All three recognition statements use a space X in `Type`, a topology, a charted
space over Euclidean four-space, a smooth manifold structure without boundary,
compactness and Hausdorff separation. The [target](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Yamabe/FourSphere.lean#L14)
is the ordinary unit sphere in Euclidean five-space. They conclude that the
type of **homeomorphisms** X ≃ₜ S⁴ is inhabited, not that there is a diffeomorphism.

| Theorem | Additional input | Fit |
|---|---|---|
| [homeomorphic_of_homotopy](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/GeometricTopology/SphereRecognition/SmoothSphere.lean#L93) | Nonempty type of continuous homotopy equivalences X ≃ₕ S⁴ | Takes the place of the final application of Freedman on a smooth representative. |
| [homeomorphic_of_H2](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/GeometricTopology/SphereRecognition/SmoothSphere.lean#L123) | Simple connectivity and trivial integral singular H₂ in OAI's model | Avoids separately formalizing the Hurewicz/Whitehead argument for the yes branch. |
| [homeomorphic_of_euler](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/GeometricTopology/SphereRecognition/EulerCharacteristic.lean#L31) | Simple connectivity and OAI's rational Euler characteristic predicate at 2 | Shortest route if we have already matched the Euler computation to that predicate. |

## The important distinction in Proposition 2.1

The smooth surgery construction shows that a suitable manifold exists. The
search algorithm returns the first certified finite PL complex, not necessarily
a triangulation of that **particular** manifold. Its certificates match π₁
and Euler characteristic, not homeomorphism type. Applying smooth recognition
to the existence witness alone would not prove anything about the output's
homeomorphism type.

A sufficient bridge is an existence proof of a compatible smooth structure
on each certified PL output, or a homeomorphism to a smooth representative
with transported invariants. It need not be computed by the recognition
reduction. Alternatively, strengthen the certificate search to guarantee this
link and reprove termination. This is a Lean interface requirement, **not**
a gap in Peng's invocation of the topological theorem. Separately, the homology
promise must hold even for nontrivial perfect π₁. The [OAI homology-sphere criterion](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicTopology/AugmentedSingular/FourManifold.lean)
assumes simple connectivity and cannot discharge that obligation by itself.
We now use [a generalization to perfect π₁](../S4Undecidability/FourHomology.lean)
and [apply it to the accepted space](../S4Undecidability/CertifiedHomology.lean).
This proves the homology promise from the closed manifold, group and Euler
data, not the classification of simply connected outputs.

## Reuse and verification

Upstream [pins Lean 4.34.1](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/lean-toolchain)
and [Mathlib d13f23b](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/lake-manifest.json);
our project uses 4.37.0. The repository has an [Apache 2.0 license](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/LICENSE).
The [Comparator challenge](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/ComparatorChallenges/SmoothPoincare.json)
permits only standard Lean axioms for the downstream smooth Poincaré statement;
that configuration is not evidence of a successful replay of the three declarations
above. Build the selected imports in a separate pinned environment first, check
their types and transitive axioms directly, then port a compatible dependency
closure or align toolchains before treating the results as available here.
Do not replace a failed import with a new axiom.
