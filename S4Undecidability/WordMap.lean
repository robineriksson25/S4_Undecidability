module

public import S4Undecidability.Basic
public import Mathlib.Computability.Reduce
public import Mathlib.Basic.Finite.Prod
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Computability of substitutions on signed words

A semantic map between free groups is realizable if an algorithm takes *any*
signed word representing its input to some word representing its output. No
normal form, test for equality in a quotient, or choice of a triviality witness
is part of the algorithm. The reduction theorems use Mathlib's computability
notion, rather than typeclass decidability of a mathematical proposition.
-/

@[expose] public section

namespace S4Undecidability.WordMap

abbrev Words (X : Type) := List (X × Bool)

variable {X Y Z : Type}

/-- The word problem for a presentation, with no promise that the input is reduced. -/
def wordProblem (rels : Set (FreeGroup X)) (w : Words X) : Prop :=
  PresentedGroup.mk rels (FreeGroup.mk w) = 1

private theorem representative (x : FreeGroup X) : ∃ w : Words X, FreeGroup.mk w = x := by
  obtain ⟨w⟩ := x
  exact ⟨w, rfl⟩

variable [Primcodable X] [Primcodable Y] [Primcodable Z]

def Realizable (f : FreeGroup X → FreeGroup Y) : Prop :=
  ∃ g : Words X → Words Y, Computable g ∧ ∀ w, FreeGroup.mk (g w) = f (FreeGroup.mk w)

namespace Realizable

variable {f g : FreeGroup X → FreeGroup Y}

theorem id : Realizable (fun w : FreeGroup X => w) :=
  ⟨_root_.id, Computable.id, fun _ => rfl⟩

theorem const (y : FreeGroup Y) : Realizable (fun _ : FreeGroup X => y) := by
  obtain ⟨v, hv⟩ := representative y
  exact ⟨fun _ => v, Computable.const v, fun _ => hv⟩

/-- A fixed homomorphism out of a finitely generated free group is implemented
by a finite lookup table of signed-letter images, followed by concatenation. -/
theorem hom [Finite X] (p : FreeGroup X →* FreeGroup Y) : Realizable p := by
  choose table htable using fun a : X × Bool => representative (p (FreeGroup.mk [a]))
  refine ⟨fun w => w.flatMap table, ?_, ?_⟩
  · exact (Primrec.list_flatMap Primrec.id
      ((Primrec.dom_finite table).comp₂ Primrec₂.right)).to_comp
  · intro w
    induction w with
    | nil => simp only [List.flatMap_nil, ← FreeGroup.one_eq_mk, map_one]
    | cons a w ih =>
      dsimp only at ih ⊢
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, htable, ih, ← map_mul,
        FreeGroup.mul_mk, List.singleton_append]

theorem comp {k : FreeGroup Y → FreeGroup Z} (hk : Realizable k) (hf : Realizable f) :
    Realizable (fun w => k (f w)) := by
  obtain ⟨u, cu, hu⟩ := hf
  obtain ⟨v, cv, hv⟩ := hk
  exact ⟨v ∘ u, cv.comp cu, fun w => (hv (u w)).trans (congrArg k (hu w))⟩

theorem mul (hf : Realizable f) (hg : Realizable g) :
    Realizable (fun w => f w * g w) := by
  obtain ⟨u, cu, hu⟩ := hf
  obtain ⟨v, cv, hv⟩ := hg
  exact ⟨fun w => u w ++ v w, Computable.list_append.comp cu cv,
    fun w => by rw [← FreeGroup.mul_mk, hu, hv]⟩

theorem inv (hf : Realizable f) : Realizable (fun w => (f w)⁻¹) := by
  obtain ⟨u, cu, hu⟩ := hf
  have flip : Primrec (fun a : Y × Bool => (a.1, !a.2)) :=
    Primrec.fst.pair (Primrec.not.comp Primrec.snd)
  have cr : Primrec (@FreeGroup.invRev Y) :=
    Primrec.list_reverse.comp (Primrec.list_map Primrec.id (flip.comp₂ Primrec₂.right))
  exact ⟨FreeGroup.invRev ∘ u, cr.to_comp.comp cu,
    fun w => by rw [Function.comp_apply, ← FreeGroup.inv_mk, hu]⟩

theorem bracket (hf : Realizable f) (hg : Realizable g) :
    Realizable (fun w => S4Undecidability.bracket (f w) (g w)) :=
  ((hf.inv.mul hg.inv).mul hf).mul hg

theorem manyOne {P : FreeGroup X → Prop} {Q : FreeGroup Y → Prop} (hf : Realizable f)
    (h : ∀ w, P w ↔ Q (f w)) :
    (fun w : Words X => P (FreeGroup.mk w)) ≤₀ (fun w : Words Y => Q (FreeGroup.mk w)) := by
  obtain ⟨u, cu, hu⟩ := hf
  exact ⟨u, cu, fun w => by simp only [hu, h]⟩

theorem not_computable {P : FreeGroup X → Prop} {Q : FreeGroup Y → Prop} (hf : Realizable f)
    (h : ∀ w, P w ↔ Q (f w)) (hp : ¬ ComputablePred (fun w : Words X => P (FreeGroup.mk w))) :
    ¬ ComputablePred (fun w : Words Y => Q (FreeGroup.mk w)) :=
  fun hq => hp (ComputablePred.computable_of_manyOneReducible (hf.manyOne h) hq)

variable {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)}

theorem wordProblem_reduction (hf : Realizable f)
    (h : ∀ w, PresentedGroup.mk R w = 1 ↔ PresentedGroup.mk S (f w) = 1) :
    wordProblem R ≤₀ wordProblem S :=
  hf.manyOne (P := fun x => PresentedGroup.mk R x = 1)
    (Q := fun y => PresentedGroup.mk S y = 1) h

theorem unsolvable (hf : Realizable f)
    (h : ∀ w, PresentedGroup.mk R w = 1 ↔ PresentedGroup.mk S (f w) = 1)
    (hp : ¬ ComputablePred (wordProblem R)) : ¬ ComputablePred (wordProblem S) :=
  fun hq => hp (ComputablePred.computable_of_manyOneReducible (hf.wordProblem_reduction h) hq)

end Realizable

end S4Undecidability.WordMap
