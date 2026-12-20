module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A real triangle representation (Peng, §3)

We use different coordinates from the diagonal conjugation in the paper.
The two off-diagonal entries of L are opposite cosines; requiring det L = 1
gives a quadratic equation for the diagonal. The angle sum formulas then
compute all powers of −KL without choosing complex eigenvectors.
-/

@[expose] public section

namespace S4Undecidability.Triangle

open Real

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable section

def K : Mat := !![0, -1; 1, 0]

def L (a b : ℝ) : Mat := !![a, -b; b, 1 - a]

theorem det_K : K.det = 1 := by simp [K, Matrix.det_fin_two_of]

theorem square_K : K ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private theorem choose_diagonal {θ : ℝ} (hθ : 0 ≤ θ) (hb : θ ≤ π / 6) :
    ∃ a : ℝ, a * (1 - a) = sin θ ^ 2 := by
  have hc := cos_le_cos_of_nonneg_of_le_pi hθ (by linarith [pi_pos] : π / 6 ≤ π) hb
  have hn : 0 ≤ cos (π / 6) := by rw [cos_pi_div_six]; positivity
  have hd : 0 ≤ 4 * cos θ ^ 2 - 3 := by
    nlinarith [sq_cos_pi_div_six]
  refine ⟨(1 + √(4 * cos θ ^ 2 - 3)) / 2, ?_⟩
  nlinarith [sq_sqrt hd, sin_sq_add_cos_sq θ]

private theorem det_L {θ a : ℝ} (ha : a * (1 - a) = sin θ ^ 2) :
    (L a (cos θ)).det = 1 := by
  rw [L, Matrix.det_fin_two_of]
  nlinarith [sin_sq_add_cos_sq θ]

private theorem cube_L {θ a : ℝ} (ha : a * (1 - a) = sin θ ^ 2) :
    L a (cos θ) ^ 3 = -1 := by
  have sq : L a (cos θ) ^ 2 = L a (cos θ) - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [sin_sq_add_cos_sq θ]
  rw [pow_succ, sq, sub_mul, one_mul, ← pow_two, sq]
  abel

private theorem product (a b : ℝ) : -(K * L a b) = !![b, 1 - a; -a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, L]

/-- A scaled rotation formula. The off-diagonal coefficients have product
−sin² θ, so the diagonal entries satisfy the cosine addition law. -/
theorem rotation_power {θ a : ℝ} (ha : a * (1 - a) = sin θ ^ 2) (n : ℕ) :
    sin θ • (-(K * L a (cos θ))) ^ n =
      !![sin θ * cos (n * θ), (1 - a) * sin (n * θ);
         -a * sin (n * θ), sin θ * cos (n * θ)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.smul_mul, ih, product, Nat.cast_succ, add_mul, one_mul,
      cos_add, sin_add]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination -sin (n * θ) * ha

private theorem projective {q : ℕ} {θ a : ℝ} (ha : a * (1 - a) = sin θ ^ 2)
    (hs : 0 < sin θ) (he : (q : ℝ) * θ = π) :
    (K * L a (cos θ)) ^ q = 1 ∨ (K * L a (cos θ)) ^ q = -1 := by
  have e : (-(K * L a (cos θ))) ^ q = -1 := by
    have h := rotation_power ha q
    rw [he, cos_pi, sin_pi] at h
    ext i j
    apply mul_left_cancel₀ hs.ne'
    have hij := congrArg (fun M : Mat => M i j) h
    fin_cases i <;> fin_cases j <;> simpa [Matrix.one_apply] using hij
  rw [neg_pow] at e
  rcases neg_one_pow_eq_or Mat q with ep | ep
  · exact Or.inr (by simpa [ep] using e)
  · exact Or.inl (by simpa [ep] using e)

/-- The matrix relations in §3, before passage to the projective action. -/
theorem matrices (q : ℕ) (hq : 7 ≤ q) :
    K.det = 1 ∧ K ^ 2 = -1 ∧
      ∃ M : Mat, M.det = 1 ∧ M ^ 3 = -1 ∧ ((K * M) ^ q = 1 ∨ (K * M) ^ q = -1) := by
  have hq' : (6 : ℝ) < q := by exact_mod_cast (show 6 < q from hq)
  have hq0 : (0 : ℝ) < q := by linarith
  have hθ : 0 < π / q := div_pos pi_pos hq0
  have hb : π / q ≤ π / 6 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hq'.le
  have hs := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos] : π / q < π)
  obtain ⟨a,ha⟩ := choose_diagonal hθ.le hb
  exact ⟨det_K, square_K, L a (cos (π / q)), det_L ha, cube_L ha,
    projective ha hs (mul_div_cancel₀ π hq0.ne')⟩

end

end S4Undecidability.Triangle
