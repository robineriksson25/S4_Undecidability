# Three-generator host group (third-party code)

This directory contains the 63 Lean source files in the local import closure
of [GroupUndecidability.Host.Existence](GroupUndecidability/Host/Existence.lean)
from [32805433/Adian-Rabin, fb4a401](https://github.com/32805433/Adian-Rabin/tree/fb4a401e8fbdba36e7b35c11fde2baa15592e185).
See Marc Kegel, Shana Yunsheng Li and Qiuyu Ren,
[Small undecidable groups and unrecognizable 4-manifolds](https://arxiv.org/abs/2609.10461v1),
Theorem 1.1 and §1.6. Copyright 2026 Qiuyu Ren; [MIT license](LICENSE).

Only two code changes were needed to compile these files against the main project's
Lean and Mathlib 4.37.0 instead of 4.33.0:

- [Machine/FixedTuringMachine.lean](GroupUndecidability/Machine/FixedTuringMachine.lean):
  explicitly import Mathlib.Computability.Halting.
- [Borisov/Model/CStage.lean](GroupUndecidability/Borisov/Model/CStage.lean):
  name the strong induction branch `ind` instead of `h`.

A trailing blank line in Borisov/Mod5/Quotient.lean was also removed.
The original challenge stubs and unrelated Adian–Rabin family theorems are
not part of the import closure. No theorem statements were changed. This is
a local library so the upstream pin cannot replace the main Lean toolchain.
[Algebraic.lean](../../Algebraic.lean) connects the host to Peng's reduction.
