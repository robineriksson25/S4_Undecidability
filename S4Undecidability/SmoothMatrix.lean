module

public import S4Undecidability.SmoothAngle

/-! # Smoothness in both directions of the torus gluing matrices -/

public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Attaching
open scoped ContDiff

variable {x : Model₃}

theorem phase_ne_zero (u : T) : phase u ≠ 0 := by
  intro h
  have he := phase_norm u
  simp [h] at he

private theorem smooth_zsmul {u : Model₃ → T} (hu : ContDiffAt ℝ ∞ (fun p => phase (u p)) x)
    (n : ℤ) : ContDiffAt ℝ ∞ (fun p => phase (n • u p)) x := by
  simp only [phase_zsmul]
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hu.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hu.pow (n+1)).inv (pow_ne_zero _ (phase_ne_zero _))

private theorem smooth_row {u v : Model₃ → T}
    (hu : ContDiffAt ℝ ∞ (fun p => phase (u p)) x)
    (hv : ContDiffAt ℝ ∞ (fun p => phase (v p)) x) (a b : ℤ) :
    ContDiffAt ℝ ∞ (fun p => phase (a • u p + b • v p)) x := by
  simp only [phase_add]
  exact (smooth_zsmul hu a).mul (smooth_zsmul hv b)

/-- No smooth lifts of the input or output angles are assumed here. -/
theorem smooth_glue (m : MatrixData) (u v : Model₃ → T) :
    (ContDiffAt ℝ ∞ (fun p => phase (glue m (u p,v p)).1) x ∧
      ContDiffAt ℝ ∞ (fun p => phase (glue m (u p,v p)).2) x) ↔
      ContDiffAt ℝ ∞ (fun p => phase (u p)) x ∧ ContDiffAt ℝ ∞ (fun p => phase (v p)) x := by
  constructor
  · rintro ⟨ha,hb⟩
    have h₁ := smooth_row hb ha m.a (-m.b)
    have h₂ := smooth_row ha hb m.d (-m.c)
    have eq (p : Model₃) := (glue m).symm_apply_apply (u p,v p)
    have e₁ (p : Model₃) : m.a • (glue m (u p,v p)).2 + -m.b • (glue m (u p,v p)).1 = u p := by
      rw [neg_smul, ← sub_eq_add_neg]
      exact congrArg Prod.fst (eq p)
    have e₂ (p : Model₃) : m.d • (glue m (u p,v p)).1 + -m.c • (glue m (u p,v p)).2 = v p := by
      rw [neg_smul, ← sub_eq_add_neg]
      exact congrArg Prod.snd (eq p)
    simp only [e₁] at h₁
    simp only [e₂] at h₂
    exact ⟨h₁,h₂⟩
  · rintro ⟨hu,hv⟩
    exact ⟨smooth_row hu hv m.c m.a, smooth_row hu hv m.d m.b⟩

end S4Undecidability.FilledSpace

end
