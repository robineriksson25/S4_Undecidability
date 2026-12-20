import S4Undecidability.Action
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
