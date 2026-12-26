# OpenAI topology proofs

## Star-cover van Kampen theorem

These five Lean files are the import closure, excluding Mathlib, of
[UniversalProperty.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicTopology/VanKampen/UniversalProperty.lean)
in [openai/math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicTopology/VanKampen),
revision `231fff3d84657fd4e36282e32c099d048bbe6b68`, under the
[Apache License 2.0](LICENSE). Upstream pins Lean 4.34.1.

Local changes for Lean 4.37: adaptation notices, use of the explicit
endomorphism constructor and projection in Paths, and the current spelling
of continuous_subtypeVal in Subdivision. No theorem statements changed.

The van Kampen theorem uses traversal order (Mathlib's opposite group).
[Gluing](../../S4Undecidability/Gluing.lean) and
[Pieces](../../S4Undecidability/Pieces.lean) use that convention internally,
converting explicitly where Mathlib fundamental groups enter or leave the proof.
This import does not include the OpenAI sphere recognition or smooth surgery libraries.

## Integral singular homology and path descent

The 41 further Lean files are the non-Mathlib import closure of
[TopDegree](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicTopology/AugmentedSingular/TopDegree.lean)
and [LowDegrees](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicTopology/AugmentedSingular/LowDegrees.lean)
at the same revision and under the same license. They span AugmentedComplex,
AugmentedSingular, FaceSystem, PathDescent and SimplexGeometry. The port adds
notices, updates subtype continuity names and whitespace, specifies linear
map addition and subtraction in AugmentedComplex, projects endomorphisms to
paths in PathDescent.Transport, and converts homeomorphisms to continuous maps
explicitly in AugmentedSingular.Curves.

The ordinary homology in [Complex](OAI/AlgebraicTopology/AugmentedSingular/Complex.lean)
uses finite chains on continuous singular simplices. Internal augmented
degree n+1 corresponds to ordinary degree n. For Lemma 3.1 we adapt proofs
from LocalSections, LowDegrees, LocalOrientations, TopDegree and the
[FourManifold atlas argument](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicTopology/AugmentedSingular/FourManifold.lean)
in the project modules Monodromy, PerfectH1, IntegralStalk, PerfectDuality
and Lemma31. In particular, we do **not** assume the filling is simply
connected. A perfect group has no nontrivial integral affine action, which
allows the extension argument for the local primitive torsors to go through.

## Four-dimensional homology and Euler characteristic

Four additional files at the same revision and license complete the import
closure of [FourManifold](OAI/AlgebraicTopology/AugmentedSingular/FourManifold.lean):
that module, EulerOpenCover, EulerCharacteristic and CoefficientChange.
Local changes are notices and whitespace. The project uses the upstream
definition of an integral homology four-sphere. [FourHomology](../../S4Undecidability/FourHomology.lean)
adapts the proof to perfect fundamental groups by using affine monodromy over
commutative rings, in particular ℚ and ℤ/r. This leaves the upstream
simply connected theorem unchanged.
