# Topology reuse review: ExoticFourSphere

Inspected [manolesc/ExoticFourSphere at 5845c7a](https://github.com/manolesc/ExoticFourSphere/tree/5845c7a2c1838138f1b73a862cb7225736977f77)
(7 December 2026). This is a source and compatibility review, **not** a replay
or endorsement of the exotic sphere claim. No upstream source is vendored and
the project has no dependency on this repository.

## The closest match to Peng §8

[FourSphereHomotopyEquiv.lean:15](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/FourManifoldQuotient/CellHolonomy/FourSphereHomotopyEquiv.lean#L15)
contains a proof of `homotopyEquiv_unitSphere_four_of_homology`. It takes a space X,
a Hausdorff finite CW complex C, X homotopy equivalent to C, simple connectivity of X,
vanishing integral homology in degrees 1–3 and ≥5, and H₄ ≅ ℤ. It returns a homotopy
equivalence with the unit four-sphere. The proof passes through connectivity,
a sphere map, a cofiber and weak equivalence. This is much closer to the recognition
argument than the repository's [headline theorem](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/ExoticFourSphere.lean).
The abstract CW version is preferable: it does not require a smooth structure on
an arbitrary complex returned by Peng's certificate search.

To apply it, relate the finite triangulation to a finite CW space, match the integer
homology definitions, and derive simple connectivity from path connectivity and trivial
fundamental group. The conclusion is **not a homeomorphism**. Freedman's TOP theorem
remains a separate obligation. An obstruction to diffeomorphism does not obstruct a
homeomorphism.

The [Euler-characteristic variant](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/FourManifoldQuotient/CellHolonomy/HomotopyEquivFourSphere.lean#L13)
takes two explicit Fact instances, supplied in
[ClosedFourManifoldHomology.lean](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/FourManifoldQuotient/CellHolonomy/ClosedFourManifoldHomology.lean#L140).
Their [hypotheses](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/FourManifoldQuotient/CellHolonomy/FourSphereRecognitionHypotheses.lean#L17)
require simply connected smooth closed manifolds. This cannot justify the **all-input**
homology promise in §2: a perfect fundamental group need not be trivial.

## Smaller candidates for §2

| Source (links fixed to the inspected commit) | Application and limitations |
|---|---|
| [OpenCoverPushoutEquiv:355](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/ClassicalDifferentialTopology/ClassicalTopology/FundamentalGroupPushout/OpenCoverPushoutEquiv.lean#L355) | van Kampen with path-connected open sets and a common path-connected pairwise intersection; gives Mathlib's Monoid.PushoutI. Use two open collar thickenings **one surgery at a time**. Need the maps of the overlap and the quotient by the killed loop; edge maps here need not be injective. |
| [FundamentalGroupFirstHomology:727](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/ClassicalDifferentialTopology/ClassicalTopology/HomotopyTheory/FundamentalGroupFirstHomology.lean#L727) | Surjectivity from the abelianization of π₁ for a path-connected space suffices for H₁ = 0 given perfectness. Injectivity is also proved there. |
| [OpenCoverRankSum:38](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/ClassicalDifferentialTopology/ClassicalTopology/SingularHomology/OpenCoverRankSum.lean#L38) | Candidate for Euler additivity after verifying finiteness, dimension bounds and open-cover hypotheses. |
| [InteriorTubeComplement:17](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/SmoothHandleModel/SmoothHandles/InteriorTubeComplement.lean#L17) | Exterior and collars for a **given** open tubular parametrization (r=1, k=2, e=3); not an existence theorem for disjoint framed representatives. |
| [SimplyConnected:95](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/ClassicalDifferentialTopology/ClassicalTopology/Sphere/SimplyConnected.lean#L95) | S² for the surgery boundary and S⁴ for the negative recognition case. |

## Compatibility evidence and recommendation

Upstream [Lean 4.33.1](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/lean-toolchain)
and [Mathlib 0df444a](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/lakefile.toml)
differ from our 4.37.0 pins. In a temporary checkout against our environment:

- StraightLineHomotopy compiled. PathCodRestrict and AdmissibleSubdivision did not,
  so the pushout result was blocked by its imports. For example, AdmissibleSubdivision:20
  expects a continuous map where it receives a path. DeckTransformation:36 has a similar issue.
- FundamentalGroupProduct:22 failed at an equality between path classes versus
  endomorphisms. Instead, [Summand.lean](../S4Undecidability/Summand.lean) proves
  the product isomorphism directly via bijectivity and endomorphism extensionality,
  then uses [Mathlib's windingNumberIso](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Topology/Covering/FundamentalGroupCircle.lean#L52).
- Counting local imports recursively (including the entry module; excluding Mathlib)
  gives 5 modules for the open-cover result, 4 for first homology, 119 for the CW
  homotopy result. The large chain was not compiled. No need to bring in gauge theory.
- I found no explicit code license in the inspected tree. Clarify permission before
  redistributing source. For now use independent proofs from Mathlib. If porting becomes
  appropriate, start with the five-module van Kampen chain and audit transitive axioms
  before relying on it. No general stellar-certificate algorithm or Freedman proof
  was identified in this review.
