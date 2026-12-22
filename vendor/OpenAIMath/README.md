# OpenAI star-cover van Kampen theorem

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
