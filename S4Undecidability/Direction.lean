module

public import S4Undecidability.Placement
public import S4Undecidability.Slices
import Mathlib.Tactic.Ring

/-!
# Reading partner directions (Peng, §§6.2–6.3)

The difference between the two letters of a code is p times the direction
of the partner, computed in ℤ/p². Importantly, reducing this difference
directly modulo p always gives zero: cancel p by reducing the *coefficient*.
-/

@[expose] public section

namespace S4Undecidability.Direction

open Support Placement Slices

/-- The representative in [0,178] used for the first letter. -/
def orig (r : Index) : Primary := r.val

/-- The second letter is in the same residue class, even for positions
whose entry is the empty word. Only used positions are ever decoded. -/
def dest (r : Index) : Primary :=
  orig r + if partner r = r + 1 then 179 else -179

@[simp] theorem residue_orig (r : Index) : residue (orig r) = r := by
  rw [orig, map_natCast, ZMod.natCast_zmod_val]

@[simp] theorem residue_dest (r : Index) : residue (dest r) = r := by
  have h : residue 179 = 0 := by decide
  rw [dest, map_add, residue_orig]
  split <;> simp [h]

theorem ne (r : Index) : orig r ≠ dest r := by
  unfold dest
  split <;> simp <;> decide

@[simp] theorem orig_zero : orig 0 = 0 := by decide
@[simp] theorem orig_one : orig 1 = 1 := by decide
@[simp] theorem dest_zero : dest 0 = 179 := by decide
@[simp] theorem dest_one : dest 1 = 1 - 179 := by decide

theorem mul_p_zero (a : Primary) : a * 179 = 0 ↔ residue a = 0 := by
  have h : ((a.val * 179 : ℕ) : Primary) = 0 ↔ (a.val : Index) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul_iff_right (by decide : 0 < 179)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat] at h
  simpa only [residue, ZMod.castHom_apply, ZMod.cast_eq_val] using h

theorem mul_p_eq (a b : Primary) : a * 179 = b * 179 ↔ residue a = residue b := by
  rw [← sub_eq_zero, ← sub_mul, mul_p_zero, map_sub, sub_eq_zero]

private theorem coefficient {r : Index} (hr : used r) :
    ∃ d : Primary, dest r - orig r = d * 179 ∧ residue d = partner r - r := by
  by_cases hp : partner r = r + 1
  · exact ⟨1, by simp [dest, hp], by simp [hp]⟩
  · have hm := (partner_step hr).resolve_left hp
    refine ⟨-1, by simp [dest, hp], ?_⟩
    rw [map_neg, map_one, hm]
    ring

/-- Compare any directed displacement (measured in multiples of p). -/
theorem displacement {r : Index} (hr : used r) (a b d : Primary) :
    (a * dest r + b) - (a * orig r + b) = d * 179 ↔
    (residue a * partner r + residue b) - (residue a * r + residue b) = residue d := by
  obtain ⟨t,ht,ht'⟩ := coefficient hr
  rw [add_sub_add_right_eq_sub, ← mul_sub, ht, ← mul_assoc, mul_p_eq, map_mul, ht',
    add_sub_add_right_eq_sub, mul_sub]

/-- At residue zero the positive direction is retained exactly when the
partner moves to residue one. -/
theorem match_iff {a b : Primary} {r : Index} (hr : used r)
    (h0 : residue a * r + residue b = 0) :
    (a * dest r + b) - (a * orig r + b) = 179 ↔ residue a * partner r + residue b = 1 := by
  simpa only [one_mul, h0, sub_zero, map_one] using displacement hr a b 1

/-- At residue one the negative direction is retained exactly when the
partner moves to residue zero. -/
theorem back_iff {a b : Primary} {r : Index} (hr : used r)
    (h1 : residue a * r + residue b = 1) :
    (a * dest r + b) - (a * orig r + b) = -179 ↔ residue a * partner r + residue b = 0 := by
  simpa only [neg_mul, one_mul, h1, map_neg, map_one, sub_eq_iff_eq_add, neg_add_cancel]
    using displacement hr a b (-1)

/-- On a chosen slot no reduction occurs between the lifts of the two positions.
Both substitutions therefore take exactly the same form after translation. -/
theorem translate {r : Index} (hr : 44 ≤ r.val ∧ r.val ≤ 84) (hp : partner r = r + 1) :
    dest r - orig r = 179 ∧ orig (r+1) - orig r = 1 ∧ dest (r+1) - orig r = 1-179 := by
  let _ : Fact (1 < 179) := ⟨by decide⟩
  have hv : (r + 1).val = r.val + 1 := by
    rw [ZMod.val_add_of_lt, ZMod.val_one]
    rw [ZMod.val_one]; omega
  have ho : orig (r + 1) = orig r + 1 := by simp [orig, hv]
  have hm : partner (r + 1) = r := by rw [← hp, partner_involutive r]
  have hn : partner (r + 1) ≠ r + 1 + 1 := by
    rw [hm, add_assoc]
    exact fun h => (by decide : (1 : Index) + 1 ≠ 0) (add_eq_left.mp h.symm)
  refine ⟨by simp [dest, hp], by simp [ho], ?_⟩
  rw [dest, ite_eq_right hn, ho]
  ring

theorem translate_zero :
    dest 0 - orig 0 = 179 ∧ orig (0+1) - orig 0 = 1 ∧ dest (0+1) - orig 0 = 1-179 := by
  simp

/-- Reading the two selected positions always gives equal images in Q.
Empty entries cause no problem, even if their partners are relators. -/
theorem pair_equal {X : Type*} {rels : Set (FreeGroup X)} (t : Table rels)
    {a b : Primary} {r s : Index} (ha : IsUnit a)
    (h0 : residue a * r + residue b = 0) (h1 : residue a * s + residue b = 1) :
    (if (a * dest r + b) - (a * orig r + b) = 179
      then Fresh.extend (PresentedGroup.mk rels) (t.word r) else 1) =
    (if (a * dest s + b) - (a * orig s + b) = -179
      then Fresh.extend (PresentedGroup.mk rels) (t.word s) else 1) := by
  have inj {i j : Index} :
      residue a * i + residue b = residue a * j + residue b ↔ i = j := by
    rw [add_left_inj, (ha.map residue).mul_right_inj]
  have fst (hr : used r) :
      (a * dest r + b) - (a * orig r + b) = 179 ↔ partner r = s :=
    (match_iff hr h0).trans (by rw [← h1, inj])
  have snd (hs : used s) :
      (a * dest s + b) - (a * orig s + b) = -179 ↔ partner r = s := by
    rw [back_iff hs h1, ← h0, inj]
    exact ⟨fun h => by rw [← h, partner_involutive s],
      fun h => by rw [← h, partner_involutive r]⟩
  by_cases hp : partner r = s
  · have eq : Fresh.extend (PresentedGroup.mk rels) (t.word r) =
        Fresh.extend (PresentedGroup.mk rels) (t.word s) := hp ▸ t.equal r
    by_cases hr : used r
    · rw [ite_eq_left ((fst hr).mpr hp), eq]
      by_cases hs : used s
      · rw [ite_eq_left ((snd hs).mpr hp)]
      · simp [t.support s hs]
    · rw [← eq]
      simp [t.support r hr]
  · trans 1
    · by_cases hr : used r
      · rw [ite_eq_right ((fst hr).not.mpr hp)]
      · simp [t.support r hr]
    · by_cases hs : used s
      · rw [ite_eq_right ((snd hs).not.mpr hp)]
      · simp [t.support s hs]

end S4Undecidability.Direction
