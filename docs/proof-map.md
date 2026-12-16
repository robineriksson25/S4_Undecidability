# Peng v1: proof map and verification plan

Source: Xuyang Peng, [Topological unrecognizability of the four-sphere](https://hexagonmath.org/2612.02090v1),
Hexagon 2612.02090v1, pp. 1–16. SHA-256 of the reviewed PDF:
`f302fb94fe2a64e8dccc894fcad8a0504c689cbf22277f1775ee9adaa343a37c`.
This is a working reconstruction, not a certification. References below use the v1 numbering.
For Lean status see the [project index](../README.md). An unchecked step is not a counterexample.

## What has to be proved

Given a word in a fixed finite presentation Q₀ with unsolvable word problem, produce a
finite abstract simplicial complex **by a total computable map on word codes**. Every output
must triangulate a closed connected oriented PL integral homology four-sphere. A
recognizer need only halt and answer correctly on that promise. The target equivalence
is TOP homeomorphism, not PL homeomorphism or diffeomorphism.

Read the logical chain in this order, not page order:

1. **§6, pp. 10–12:** w = 1 in Q₀ iff the coded commutator u(w) belongs to Z ≤ L.
2. **§7, pp. 13–15:** u(w) ∈ Z iff its two copies coincide in B, i.e. U(w) = 1.
   Together these prove Proposition 5.1, not yet a statement about manifolds.
3. **§5, pp. 9–10:** U(w) = 1 iff V(w) = [e,U(w)] = 1 in K. In the other case V(w)
   has **infinite** order. Nonidentity alone is insufficient at the next step.
4. **§§3–4, pp. 5–9:** in the trivial branch G(V) collapses. In the infinite-order branch
   K embeds in G(V). No claim is needed for nonidentity torsion inputs.
5. **§2 and §8, pp. 4–5, 15:** realize G(V) as π₁ of a promised output. Trivial π₁
   implies TOP sphere by the homotopy argument and Freedman. An embedded K excludes
   the sphere by nontriviality of π₁. Compose with any promised recognizer to decide
   the original word problem (Theorems 1.2 and 1.1).
6. **Corollary 1.3, pp. 1–2:** separate downstream target. Form D # M(w); check the
   homology equivalence, bicollared Schoenflies in the yes case, and strict generator
   rank increase by Grushko in the no case. Not needed for Theorem 1.1.

Convention: x^y = y⁻¹xy; [x,y] = x⁻¹y⁻¹xy. Mathlib's commutator uses the other
orientation. Compare words, not just their vanishing, in products or substitutions.

## Local proof obligations and failure tests

### §6 → §7: encode a membership problem

- Obtain a fixed finite presentation with at most seven generators and at most 21
  generators plus relators. A bare existence theorem with no size bound is insufficient.
  Add z by free product. Verify (6.2) by reduced words; generate (w,1) from
  diagonals and (r,1) using normal closure. No effective extraction of a triviality
  witness from w is allowed.
- Lemma 6.1: the positive code aᵤ aᵥʲ aᵤ⁴⁰ aᵥʲ aᵤ has length ≥ 44 (1 ≤ j ≤ 8).
  Prove the prefix and suffix bounds **before** defining a homomorphism by decoding.
  A rigorous cancellation proof can track surviving middle subwords of each factor.
  The decoder is defined on the generated subgroup, not the ambient free group.
- Proposition 6.2, forward: track both the residue and the direction modulo 179².
  A retained code in one coordinate forces the matching position in the other, even
  if its entry is empty. Reversed pairs still have equal images in Q₀ * ℤ.
- Reverse: translations by the negative even starts 44,…,84 use identical substitutions
  at 0 and 1. Their remaining support avoids [44,85] modulo 179. Check [D,W] at 0,
  at 1, and in all other factors separately. Only u(w), not D, must be computable.
- §7.1: check the order of 2 modulo 179² and its simultaneous slice action mod 5.
  Derive Tˢ = T² and [A,Tᴺ] = 1 before indexing conjugates by CRT. Only translations
  and reflection have the particular independence asserted; arbitrary primary affine
  maps may permute slices.
- Lemma 7.1: first compare the reflected and untranslated relators by cancellation
  with W kept in its literal order. Step two generates the five-cycle. Only after
  deriving every δᵢ = 1 may we use the direct-product universal property. Transport
  equality on W to its entire orbit. Check zero exponent sums of R separately.
- Lemma 7.2: build the amalgam over the **same** Z in each factor. Prove the common
  affine action preserves Z, descends to automorphisms and obeys the right-action
  relation. Check every B-relator under b ↦ aτ, s ↦ σ. The model must separate the
  copies, not merely identify Z. No injectivity of the full map out of B is needed.

### §§5, 4 and 3: amplify, separate and preserve

- Lemma 5.2: use the nine actual relations of (5.2). Copies c,d act on words in b,s
  by the same conjugations as b,s. This transports the normal closure of R into the
  centralizer of e. For the converse, (5.3) and the alternating normal form suffice.
  An independent check is to act on B × ℤ by left multiplication for b,s, conjugation
  for c,d, and an integer shift over the identity for e. For U ≠ 1, [e,U] translates
  the fiber over 1 by −1. This tests every positive power without an amalgam.
- Lemma 3.1: distinguish perfectness, generation by differences, centrality of h^q,
  and infinite order of h. Verify the filling slopes, determinant, and lift correction
  with the sign of β = (ε−q)/6. Finite projective order alone cannot give infinite
  order upstairs: the corrected central translation must be nonzero.
- Lemma 4.2: CRT isolates conjugation on one positive-index group, not on H₀.
  Cancel the unchanged suffix of P in increasing vertex order. Then peel the later
  neighbors from Lᵢ; the remaining Rᵢ is fixed since it uses distinguished letters.
  Use generation by differences twice. In the trivial branch collapse H₀ first.
- Lemma 4.3: keep only characters with index ≥ the next stage. Check their restrictions
  on the common subgroup; χᵢ(Rᵢ) = 0 gives trivial intersection and χᵢ(hᵢ) = 1 gives
  infinite order. Do not extend χᵢ after attaching Hᵢ. At the last attachment check
  tᵃ(Vt⁻¹)ᵇ = Vᵇtᵃ⁻ᵇ in the retained K × ℤ. The composite embedding, not merely the
  existence of a homomorphism into a model, is required.

### §§2 and 8: realization and effectiveness

- Justify the disjoint framed circles, π₁ of the exterior, van Kampen quotient and
  simultaneous elimination of yᵢ (no Bᵢ involves a yⱼ). Use perfectness and χ = 2,
  Poincaré duality and UCT to exclude torsion in H₂, not just show rank zero.
- Separate smooth existence from the search algorithm. Specify finite codes, decidable
  stellar moves on links and inverse presentation maps with normal-closure certificates.
  Prove soundness for **every** passing complex and existence of at least one certificate
  via smooth triangulation and stellar equivalence. Dovetail by total length; never
  assume decidable isomorphism of presentations.
- Instantiate the five vertices in order b,s,c,d,e and the six primes 7,11,13,17,19,23.
  Check the surgery words against (4.2)–(4.3). For the yes branch derive vanishing
  of π₂ and π₃, obtain a degree-one sphere map, use homological Whitehead, then
  topological four-dimensional Poincaré. These are substantive external obligations.

## Reuse survey (Lean / Mathlib v4.37.0)

Checked the pinned sources, not just latest documentation. Paths below are relative to
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.37.0/Mathlib).
“No match” describes this search, not a proof of absence.

| Need | Starting point | Remaining work |
|---|---|---|
| Presentations, substitutions | `GroupTheory/FreeGroup/Basic`, `GroupTheory/PresentedGroup`: lift, induction, mk_eq_one_iff, toGroup | Concrete alphabets and relators; computable word codes separate from quotient elements |
| Amalgams | [PushoutI](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/PushoutI.html): of_injective, inf_of_range_eq_base_range, Reduced.eq_empty_of_mem_range | Edge injections, transport actions and explicit model maps |
| Group actions, CRT | `GroupTheory/SemidirectProduct`, `GroupTheory/Subgroup/Centralizer`, Nat.chineseRemainderOfFinset, ZMod | Match right conjugation and prove the particular period and support claims |
| Decision problems | `Computability/Reduce`, `Partrec`, `Halting`, `Primrec/List` | Partial algorithms total only on promised inputs; no reduction to mere classical Decidable |
| Spaces | `AlgebraicTopology/FundamentalGroupoid`, `SingularHomology`, `SimplicialComplex/Basic` | No complete surgery/triangulation recognition pipeline found. `Geometry/Manifold/PoincareConjecture` points to wanted statements, not a proof of Freedman |

**External reuse candidate.** [Kegel–Li–Ren §1.6](https://arxiv.org/pdf/2609.10461v1#page=4)
and their [Adian–Rabin repository](https://github.com/32805433/Adian-Rabin) report
`Undecidability.exists_three_generator_nine_relator_group_with_unsolvable_word_problem`.
Three generators and nine relators meet both §6 bounds. Before reuse, pin a revision,
check the exact statement and encodings, toolchain, license, and transitive axioms,
and replay the proof. It is **not** imported here. The external
[computational-paths van Kampen work](https://zenodo.org/records/21779002) also
requires a comparison with the actual spaces and hypotheses in §2.

## Verification policy

Use small imports and build the proof library. For each milestone record the paper
interface, explicit hypotheses, any alternative argument, and unresolved bridges.
Check exported results with `#print axioms`; distinguish Lean's standard principles
from placeholders or new axioms. Keep conjectures in this ledger, not as declarations
that silently enable later proofs. Report a gap only with the precise failed inference
and evidence; a missing library theorem or an alternative proof is not such evidence.
