module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# Attaching one group along a cyclic factor (Peng, §4.3)

The common group is ℤ × C. Its first generator maps to x in the old
group and to h in the new factor. Injectivity on the old side requires
that *no* nonzero power of x lies in C; x having infinite order alone
would not suffice. Only characters killing x are extended.
-/

public section

namespace S4Undecidability.Attach

open Monoid

variable {E H : Type} [Group E] [Group H]

/-- Data needed for the induction after a single attachment. -/
structure Step (x : E) (h : H) (C : Subgroup E) where
  carrier : Type
  [group : Group carrier]
  left : E →* carrier
  right : H →* carrier
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  identify : left x = right h
  commute : ∀ y : H, ∀ c ∈ C, Commute (right y) (left c)
  extend : ∀ χ : E →* Multiplicative ℤ, χ x = 1 →
    ∃ ψ : carrier →* Multiplicative ℤ, (∀ e, ψ (left e) = χ e) ∧ ∀ y, ψ (right y) = 1

attribute [instance] Step.group

section Binary

variable {D A B : Type} [Group D] [Group A] [Group B]

/-- Two vertices in the wide pushout diagram. -/
private def side (A B : Type) : Bool → Type
  | false => A
  | true => B

private instance sideGroup : ∀ i, Group (side A B i)
  | false => ‹Group A›
  | true => ‹Group B›

private def legs (f : D →* A) (g : D →* B) : ∀ i, D →* side A B i
  | false => f
  | true => g

private def out (f : A →* Multiplicative ℤ) (g : B →* Multiplicative ℤ) :
    ∀ i, side A B i →* Multiplicative ℤ
  | false => f
  | true => g

private theorem lift_pair (f : D →* A) (g : D →* B)
    (u : A →* Multiplicative ℤ) (v : B →* Multiplicative ℤ) (eq : u.comp f = v.comp g) :
    ∃ ψ : PushoutI (legs f g) →* Multiplicative ℤ,
      (∀ a : A, ψ (PushoutI.of false a) = u a) ∧
      (∀ b : B, ψ (PushoutI.of true b) = v b) := by
  have agree : ∀ i, (out u v i).comp (legs f g i) = u.comp f := by
    rintro (_ | _)
    · rfl
    · exact eq.symm
  refine ⟨PushoutI.lift (out u v) (u.comp f) agree, ?_, ?_⟩
  · intro a; exact PushoutI.lift_of _ _ agree (i := false) a
  · intro b; exact PushoutI.lift_of _ _ agree (i := true) b

end Binary

/-- Construct E ∗[ℤ × C] (H × C) with the indicated integer-character property. -/
noncomputable def attach (x : E) (h : H) (C : Subgroup E)
    (hc : ∀ c ∈ C, Commute x c) (hx : ∀ n : ℤ, x ^ n ∈ C → n = 0)
    (hh : ∀ n : ℤ, h ^ n = 1 → n = 0) : Step x h C := by
  let f : Multiplicative ℤ × C →* E :=
    (zpowersHom E x).noncommCoprod C.subtype fun n c => (hc c c.property).zpow_left n.toAdd
  let g : Multiplicative ℤ × C →* H × C :=
    (zpowersHom H h).prodMap (MonoidHom.id C)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨n,c⟩ he
    change x ^ n.toAdd * (c : E) = 1 at he
    have hn := hx n.toAdd ((mul_eq_one_iff_eq_inv.mp he).symm ▸ C.inv_mem c.property)
    have hd : (c : E) = 1 := by simpa [hn] using he
    exact Prod.ext (show n = 1 from congrArg Multiplicative.ofAdd hn) (Subtype.ext hd)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_one]
    rintro ⟨n,c⟩ he
    change (h ^ n.toAdd, c) = (1,1) at he
    exact Prod.ext (congrArg Multiplicative.ofAdd (hh _ (Prod.mk.inj he).1)) (Prod.mk.inj he).2
  have inj : ∀ i, Function.Injective (legs f g i) := by
    rintro (_ | _)
    · exact hf
    · exact hg
  let l : E →* PushoutI (legs f g) := PushoutI.of (φ := legs f g) false
  let r : H × C →* PushoutI (legs f g) := PushoutI.of (φ := legs f g) true
  have glue (n : ℤ) (c : C) : l (x ^ n * c) = r (h ^ n, c) :=
    (PushoutI.of_apply_eq_base (legs f g) false (Multiplicative.ofAdd n,c)).trans
      (PushoutI.of_apply_eq_base (legs f g) true (Multiplicative.ofAdd n,c)).symm
  refine { carrier := PushoutI (legs f g)
           left := l
           right := r.comp (MonoidHom.inl H C)
           left_inj := PushoutI.of_injective inj false
           right_inj := ?_
           identify := ?_
           commute := ?_
           extend := ?_ }
  · intro y z he
    exact congrArg Prod.fst (PushoutI.of_injective inj true he)
  · simpa using glue 1 1
  · intro y c hc'
    have ec : l c = r (1,⟨c,hc'⟩) := by simpa using glue 0 ⟨c,hc'⟩
    rw [ec]
    exact (MonoidHom.commute_inl_inr y (⟨c,hc'⟩ : C)).map r
  · intro χ hχ
    let v := (χ.comp C.subtype).comp (MonoidHom.snd H C)
    have agreement : χ.comp f = v.comp g := by
      apply MonoidHom.ext
      rintro ⟨n,c⟩
      change χ (x ^ n.toAdd * (c : E)) = χ c
      rw [map_mul, map_zpow, hχ, one_zpow, one_mul]
    obtain ⟨ψ, hl, hr⟩ := lift_pair f g χ v agreement
    refine ⟨ψ, hl, ?_⟩
    intro y
    exact (hr (y,1)).trans (map_one χ)

end S4Undecidability.Attach
