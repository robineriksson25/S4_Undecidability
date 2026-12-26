import S4Undecidability.CertifiedHomology
import GroupUndecidability.Host.Existence

/-!
# The unconditional algebraic reduction

We import the actual three-generator host construction of Kegel–Li–Ren
(see vendor/AdianRabin/README.md), not its comparator challenge.
The signed-word predicates are definitionally equal. The only bridges to
the source are projection of a record field and forgetting normal generation.

These statements concern group presentations, not recognition of manifolds.
-/

namespace S4Undecidability.Algebraic

open WordMap Family Presentation Source

theorem source : Source.ThreeNine := by
  obtain ⟨p, _, hp⟩ := Undecidability.Host.exists_threeNineHost
  exact ⟨p.relator, hp⟩

/-- The algebraic alternative of §8 with both inputs discharged. -/
theorem alternative :
    ∃ (p : Slots) (k : Set (FreeGroup PathSystem.Vertex))
      (out : Words (Fin 3) → Family.Code),
      ¬ ComputablePred (wordProblem (relations p)) ∧
      k.Finite ∧ ¬ ComputablePred (wordProblem k) ∧ Computable out ∧
      ∀ w, Family.Perfect (out w) ∧
        (Trivial (out w) ↔ wordProblem (relations p) w) ∧
        (¬ wordProblem (relations p) w →
          ∃ j : PresentedGroup k →* PresentedGroup (decode (out w)), Function.Injective j) :=
  Source.algebraic_alternative source Action.orders

/-- No procedure, even one allowed to diverge on inputs outside the promise,
recognizes triviality among perfect groups on this fixed presentation alphabet. -/
theorem no_recognizer : ¬ RecognizableOn Family.Perfect Family.Trivial :=
  Action.no_recognizer source

end S4Undecidability.Algebraic

namespace S4Undecidability.Recognition

open WordMap Family Certificate

variable {Y : Type} [Primcodable Y] {T : Y → Type} [∀ y, TopologicalSpace (T y)]
    {promise : Y → Prop} (s : Search T promise)
    (classify : ∀ y, promise y → SimplyConnectedSpace (T y) → Nonempty (T y ≃ₜ Sphere4))

include s classify

/-- Theorem 1.2 conditional on the search certificates and geometric classification.
The same finitely presented K embeds in every negative output. -/
theorem alternative :
    ∃ (p : Source.Slots) (k : Set (FreeGroup PathSystem.Vertex)) (f : Words (Fin 3) → Y),
      ¬ ComputablePred (wordProblem (Source.relations p)) ∧
      k.Finite ∧ ¬ ComputablePred (wordProblem k) ∧ Computable f ∧
      ∀ w, promise (f w) ∧
        (wordProblem (Source.relations p) w ↔ Nonempty (T (f w) ≃ₜ Sphere4)) ∧
        (¬ wordProblem (Source.relations p) w →
          ∃ x : T (f w), ∃ j : PresentedGroup k →* FundamentalGroup (T (f w)) x,
            Function.Injective j) :=
  Certificate.alternative Algebraic.source s Sphere4 classify

/-- The remaining inputs to Theorem 1.1 are explicit; no recognition or
termination guarantee on malformed complexes is needed. -/
theorem no_recognizer : ¬ RecognizableOn promise (fun y => Nonempty (T y ≃ₜ Sphere4)) :=
  Certificate.no_recognizer Algebraic.source s Sphere4 classify

open OAI.AlgebraicTopology.AugmentedSingular

omit classify in
/-- The base promise can be validity as a PL code. Checking the closed
manifold, Euler and group data on accepted outputs suffices: the integral
homology restriction on the recognizer is a conclusion, not a verifier field. -/
theorem no_recognizer_with_homology
    (closed : ∀ c n, SurgeryCode c → s.check c n → ClosedFour (T (s.extract n)))
    (recognition : ∀ y, promise y → FourManifold.IntegralHomologySphere (T y) →
      SimplyConnectedSpace (T y) → Nonempty (T y ≃ₜ Sphere4)) :
    ¬ RecognizableOn (fun y => promise y ∧ FourManifold.IntegralHomologySphere (T y))
      (fun y => Nonempty (T y ≃ₜ Sphere4)) :=
  Certificate.no_recognizer Algebraic.source (s.withHomology closed) Sphere4
    (fun y p => recognition y p.1 p.2)

end S4Undecidability.Recognition
