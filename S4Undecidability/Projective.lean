module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The projective-line action used for the lifts in Peng §3

The extra point is represented by the horizontal line, and a finite slope
t by the line through (t,1). A determinant-one matrix maps nonzero vectors
to nonzero vectors. Normalizing therefore gives a permutation of the lines.
-/

noncomputable section
@[expose] public section

namespace S4Undecidability.Projective

abbrev P := WithBot ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def rep : P → Fin 2 → ℝ :=
  WithBot.recBotCoe ![1,0] (fun t => ![t,1])

@[simp] theorem rep_bot : rep ⊥ = ![1,0] := rfl
@[simp] theorem rep_coe (t : ℝ) : rep (t : P) = ![t,1] := rfl

theorem rep_ne_zero (x : P) : rep x ≠ 0 := by
  induction x using WithBot.recBotCoe with
  | bot => intro e; simpa using congrFun e 0
  | coe t => intro e; simpa using congrFun e 1

/-- Slope with a distinguished point at infinity. Its value at zero
is immaterial; all representatives used below are nonzero. -/
def slope (v : Fin 2 → ℝ) : P := if v 1 = 0 then ⊥ else ↑(v 0 / v 1)

@[simp] theorem slope_rep (x : P) : slope (rep x) = x := by
  induction x using WithBot.recBotCoe <;> simp [slope]

theorem slope_smul (c : ℝ) (hc : c ≠ 0) (v : Fin 2 → ℝ) :
    slope (c • v) = slope v := by
  simp [slope, hc, mul_div_mul_left _ _ hc]

theorem scale_slope (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • rep (slope v) := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i; fin_cases i <;> simp [h0, h]
    refine ⟨v 0, h0, ?_⟩
    funext i; fin_cases i <;> simp [slope, h]
  · refine ⟨v 1, h, ?_⟩
    funext i; fin_cases i <;> simp [slope, h, mul_div_cancel₀ _ h]

theorem mulVec_rep_ne_zero (A : Mat) (h : A.det = 1) (x : P) : A.mulVec (rep x) ≠ 0 := by
  intro hv
  apply rep_ne_zero x
  have e := congrArg A⁻¹.mulVec hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [h]; exact isUnit_one),
    Matrix.one_mulVec, Matrix.mulVec_zero] at e
  exact e

def transform (A : Mat) (x : P) := slope (A.mulVec (rep x))

theorem transform_mul (A B : Mat) (hb : B.det = 1) (x : P) :
    transform (A * B) x = transform A (transform B x) := by
  obtain ⟨c,hc,he⟩ := scale_slope _ (mulVec_rep_ne_zero B hb x)
  change B.mulVec (rep x) = c • rep (transform B x) at he
  rw [transform, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, slope_smul c hc]
  rfl

@[simp] theorem transform_one (x : P) : transform 1 x = x := by
  simp [transform]

/-- A determinant-one matrix acts by a permutation of the projective line. -/
def act (A : Mat) (h : A.det = 1) : Equiv.Perm P where
  toFun := transform A
  invFun := transform A⁻¹
  left_inv x := by
    rw [← transform_mul A⁻¹ A h, Matrix.nonsing_inv_mul _ (by rw [h]; exact isUnit_one),
      transform_one]
  right_inv x := by
    have hu : IsUnit A.det := by rw [h]; exact isUnit_one
    have hi : A⁻¹.det = 1 := by simp [h]
    rw [← transform_mul A A⁻¹ hi, Matrix.mul_nonsing_inv _ hu, transform_one]

theorem scale (A : Mat) (h : A.det = 1) (x : P) :
    ∃ c : ℝ, c ≠ 0 ∧ A.mulVec (rep x) = c • rep (act A h x) :=
  scale_slope _ (mulVec_rep_ne_zero A h x)

theorem act_mul (A B : Mat) (ha : A.det = 1) (hb : B.det = 1) :
    act (A * B) (by rw [Matrix.det_mul, ha, hb, one_mul]) = act A ha * act B hb := by
  apply Equiv.ext
  exact transform_mul A B hb

@[simp] theorem act_one : act 1 (by simp) = 1 := by
  apply Equiv.ext
  exact transform_one

@[simp] theorem act_neg_one : act (-1) (by simp [Matrix.det_neg]) = 1 := by
  apply Equiv.ext
  intro x
  change slope ((-1 : Mat).mulVec (rep x)) = x
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, ← neg_one_smul ℝ,
    slope_smul _ (by simp), slope_rep]

end S4Undecidability.Projective
