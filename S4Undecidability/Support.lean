module

public import S4Undecidability.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod

/-! # Lifting a pair and clearing the other entries (Peng, §§6.1 and 6.3)

The factors may be different groups. We do not assume that the coding maps
on these two factors extend to any other factors or are injective.
-/

@[expose] public section

namespace S4Undecidability.Support

open Subgroup

variable {X A B : Type*} [Group A] [Group B]

/-- The diagonal conjugators and the one-sided relators in (6.1) suffice.
This only uses the existence of a triviality witness, not an algorithm to find it. -/
theorem pair_mem (p : FreeGroup X →* A) (q : FreeGroup X →* B)
    (H : Subgroup (A × B)) {rels : Set (FreeGroup X)}
    (diag : ∀ i, (p (FreeGroup.of i), q (FreeGroup.of i)) ∈ H)
    (rel : ∀ r ∈ rels, (p r, (1 : B)) ∈ H)
    {w : FreeGroup X} (hw : PresentedGroup.mk rels w = 1) : (p w, (1 : B)) ∈ H := by
  have all (v : FreeGroup X) : (p v, q v) ∈ H := by
    change v ∈ H.comap (p.prod q)
    have h : closure (Set.range (FreeGroup.of : X → FreeGroup X)) ≤ H.comap (p.prod q) := by
      apply (closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      exact diag i
    rw [FreeGroup.closure_range_of] at h
    exact h (mem_top _)
  have le : normalClosure rels ≤ H.comap (p.prod (1 : FreeGroup X →* B)) := by
    apply (closure_le _).mpr
    intro x hx
    obtain ⟨r,hr,hrx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨v,rfl⟩ := isConj_iff.mp hrx
    change (p (v * r * v⁻¹), (1 : B)) ∈ H
    simpa using H.mul_mem (H.mul_mem (all v) (rel r hr)) (H.inv_mem (all v))
  exact le (PresentedGroup.mk_eq_one_iff.mp hw)

abbrev Index := ZMod 179

/-- Allowed positions for the original word W, including the reserved pair. -/
def used (i : Index) : Prop := i = 0 ∨ i = 1 ∨ (44 ≤ i.val ∧ i.val ≤ 85)

/-- A translate by -r takes its i-th entry from i+r. On [44,85],
i+r lies between 88 and 169, without wrapping. Evenness of r is not needed. -/
theorem no_overlap {i r : Index} (hi : 44 ≤ i.val ∧ i.val ≤ 85)
    (hr : 44 ≤ r.val ∧ r.val ≤ 84) : ¬ used (i + r) := by
  let _ : Fact (1 < 179) := ⟨by decide⟩
  have hv := ZMod.val_add_of_lt (a := i) (b := r) (by omega)
  rintro (h | h | h)
  · rw [h, ZMod.val_zero] at hv; omega
  · rw [h, ZMod.val_one] at hv; omega
  · omega

variable {G : Index → Type*} [∀ i, Group (G i)]

/-- A set of the translates used for lifting, not the whole affine orbit. -/
def translated (T : Set (∀ i, G i)) : Prop :=
  ∀ t ∈ T, ∃ r : Index, (44 ≤ r.val ∧ r.val ≤ 84) ∧ ∀ i, ¬ used (i + r) → t i = 1

theorem block_trivial {T : Set (∀ i, G i)} (ht : translated T)
    {D : ∀ i, G i} (hd : D ∈ closure T) {i : Index} (hi : 44 ≤ i.val ∧ i.val ≤ 85) :
    D i = 1 := by
  have h : closure T ≤ (Pi.evalMonoidHom G i).ker := by
    apply (closure_le _).mpr
    intro t hmem
    obtain ⟨r,hr,hs⟩ := ht t hmem
    exact hs i (no_overlap hi hr)
  exact h hd

/-- Reverse implication of Proposition 6.2 after the two substitutions
have been computed on the chosen translates. The target u is specified
coordinatewise, so the statement also applies to dependent products. -/
theorem lift_and_clear (p : FreeGroup X →* G 0) (q : FreeGroup X →* G 1)
    (Z : Subgroup (∀ i, G i)) {T : Set (∀ i, G i)} (ht : translated T) (htz : T ⊆ Z)
    {rels : Set (FreeGroup X)}
    (diag : ∀ i, ∃ t ∈ T, t 0 = p (FreeGroup.of i) ∧ t 1 = q (FreeGroup.of i))
    (rel : ∀ r ∈ rels, ∃ t ∈ T, t 0 = p r ∧ t 1 = 1)
    {W : ∀ i, G i} (hwz : W ∈ Z) (hs : ∀ i, ¬ used i → W i = 1)
    {w : FreeGroup X} (hw : PresentedGroup.mk rels w = 1)
    {u : ∀ i, G i} (h0 : u 0 = bracket (p w) (W 0)) (hu : ∀ i, i ≠ 0 → u i = 1) :
    u ∈ Z := by
  let f := (Pi.evalMonoidHom G 0).prod (Pi.evalMonoidHom G 1)
  have h : (p w, (1 : G 1)) ∈ (closure T).map f := by
    apply pair_mem p q _ _ _ hw
    · intro i
      obtain ⟨t,ht',h₀,h₁⟩ := diag i
      exact ⟨t, subset_closure ht', Prod.ext h₀ h₁⟩
    · intro r hr
      obtain ⟨t,ht',h₀,h₁⟩ := rel r hr
      exact ⟨t, subset_closure ht', Prod.ext h₀ h₁⟩
  obtain ⟨D, hd, he⟩ := h
  have hD₀ : D 0 = p w := congrArg Prod.fst he
  have hD₁ : D 1 = 1 := congrArg Prod.snd he
  have eq : bracket D W = u := by
    funext i
    change bracket (D i) (W i) = u i
    by_cases hi : i = 0
    · subst i; rw [hD₀, h0]
    rw [hu i hi, bracket_eq_one]
    by_cases hi' : used i
    · have dx : D i = 1 := by
        rcases hi' with h | h | h
        · contradiction
        · subst i; exact hD₁
        · exact block_trivial ht hd h
      rw [dx]; exact Commute.one_left _
    rw [hs i hi']; exact Commute.one_right _
  have hdz := (closure_le Z).mpr htz hd
  rw [← eq]
  exact Z.mul_mem (Z.mul_mem (Z.mul_mem (Z.inv_mem hdz) (Z.inv_mem hwz)) hdz) hwz

end S4Undecidability.Support
