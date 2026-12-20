module

public import S4Undecidability.Projective
public import S4Undecidability.Unwrap
import Mathlib.Tactic.Ring

/-!
# Cyclic order of the real projective line

Multiply the three signed areas of the homogeneous representatives.
Each normalization factor occurs twice, so even negative scale factors
leave the orientation of triples unchanged.
-/

public section

namespace S4Undecidability.Cyclic

open Projective

noncomputable section

private def area (a b : Fin 2 → ℝ) := a 0 * b 1 - a 1 * b 0

private def orient (x y z : P) :=
  area (rep x) (rep y) * area (rep y) (rep z) * area (rep z) (rep x)

private theorem rotate (x y z : P) : orient x y z = orient y z x := by
  unfold orient; ring

private theorem reverse (x y z : P) : orient x y z = -orient x z y := by
  unfold orient area; ring

private theorem positive {x y z : P} (h : x < y) (k : y < z) : 0 < orient x y z := by
  obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (bot_lt_of_lt h).ne'
  obtain ⟨c,rfl⟩ := WithBot.ne_bot_iff_exists.mp (bot_lt_of_lt k).ne'
  have hbc := WithBot.coe_lt_coe.mp k
  by_cases hx : x = ⊥
  · subst x
    simpa [orient, area] using hbc
  obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
  have hab := WithBot.coe_lt_coe.mp h
  simpa [orient, area] using
    (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr hbc))
      (sub_pos.mpr (hab.trans hbc)))

private theorem ordered {x y z : P} (h : 0 < orient x y z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := by
  have bad : ¬ 0 < orient x z y := by rw [reverse x y z] at h; exact not_lt.mpr (neg_pos.mp h).le
  rcases lt_or_gt_of_ne hxy with a | a
  · rcases lt_or_gt_of_ne hyz with b | b
    · exact .inl ⟨a,b⟩
    · rcases lt_or_gt_of_ne hxz with c | c
      · exact (bad (positive c b)).elim
      · exact .inr (.inr ⟨c,a⟩)
  · rcases lt_or_gt_of_ne hxz with c | c
    · exfalso; apply bad; rw [← rotate y x z]; exact positive a c
    · rcases lt_or_gt_of_ne hyz with b | b
      · exact .inr (.inl ⟨b,c⟩)
      · exfalso; apply bad; rw [rotate]; exact positive b a

private theorem area_action (A : Mat) (ha : A.det = 1) (x y : Fin 2 → ℝ) :
    area (A.mulVec x) (A.mulVec y) = area x y := by
  calc
    _ = A.det * area x y := by
      simp only [area, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    _ = _ := by rw [ha, one_mul]

private theorem scaled (a b : ℝ) (x y : Fin 2 → ℝ) :
    area (a • x) (b • y) = a*b * area x y := by
  simp only [area, Pi.smul_apply, smul_eq_mul]
  ring

private theorem preserves (A : Mat) (ha : A.det = 1) (x y z : P) (h : 0 < orient x y z) :
    0 < orient (act A ha x) (act A ha y) (act A ha z) := by
  obtain ⟨a,_,ax⟩ := scale A ha x
  obtain ⟨b,_,by'⟩ := scale A ha y
  obtain ⟨c,_,cz⟩ := scale A ha z
  have he : orient x y z = (a*b*c)^2 * orient (act A ha x) (act A ha y) (act A ha z) := by
    unfold orient
    rw [← area_action A ha (rep x) (rep y), ← area_action A ha (rep y) (rep z),
      ← area_action A ha (rep z) (rep x), ax, by', cz, scaled, scaled, scaled]
    ring
  rw [he] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

/-- The determinant-one projective action admits the ordered lift of §3. -/
theorem good (A : Mat) (ha : A.det = 1) : Unwrap.good (act A ha) := by
  intro x y hx hy
  exact ordered (preserves A ha _ _ _ (positive hx hy))
    ((act A ha).injective.ne hx.ne) ((act A ha).injective.ne hy.ne)
    ((act A ha).injective.ne (hx.trans hy).ne)

theorem act_pow (A : Mat) (ha : A.det = 1) (n : ℕ) :
    act (A ^ n) (by rw [Matrix.det_pow, ha, one_pow]) = act A ha ^ n := by
  induction n with
  | zero => simp [act_one]
  | succ n ih =>
    have hd : (A ^ n).det = 1 := by rw [Matrix.det_pow, ha, one_pow]
    simpa only [pow_succ, ih] using act_mul (A ^ n) A hd ha

theorem period (A : Mat) (ha : A.det = 1) {n : ℕ} (h : A ^ n = 1 ∨ A ^ n = -1) :
    act A ha ^ n = 1 := by
  rw [← act_pow]
  rcases h with h | h <;> simp [h]

end

end S4Undecidability.Cyclic
