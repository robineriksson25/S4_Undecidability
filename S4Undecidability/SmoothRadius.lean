module

public import S4Undecidability.SmoothAngle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness in radial coordinates

On a punctured disk the modulus and unit direction can be recovered
smoothly. The two finite radial changes are linear, the change at
infinity is reciprocal, and orientation changes rotate or invert phase.
-/

public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Pants EndChart Oriented
open scoped ContDiff

variable {x : Model₃}

private theorem split_polar (r : Model₃ → ℝ) (u : Model₃ → T) (pos : ∀ p, 0 < r p) :
    ContDiffAt ℝ ∞ (fun p => (r p : ℂ) * phase (u p)) x ↔
      ContDiffAt ℝ ∞ r x ∧ ContDiffAt ℝ ∞ (fun p => phase (u p)) x := by
  constructor
  · intro h
    have norm (p : Model₃) : ‖(r p : ℂ) * phase (u p)‖ = r p := by
      rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos p)]
    have hr := h.norm ℝ (norm_pos_iff.mp ((norm x).symm ▸ pos x))
    simp only [norm] at hr
    refine ⟨hr,?_⟩
    have hr' : ContDiffAt ℝ ∞ (fun p => (r p : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hr
    have hne (p : Model₃) : (r p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos p).ne'
    have hs := (hr'.inv (hne x)).mul h
    simpa only [Pi.inv_apply, inv_mul_cancel_left₀ (hne _)] using hs
  · rintro ⟨hr,hu⟩
    have hr' : ContDiffAt ℝ ∞ (fun p => (r p : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hr
    exact hr'.mul hu

private theorem smooth_radialChart (i : Port) (t : Model₃ → Band) :
    ContDiffAt ℝ ∞ (fun p => (radialChart i (t p)).val) x ↔
      ContDiffAt ℝ ∞ (fun p => (t p).val) x := by
  have h₁ : ContDiffAt ℝ ∞ (fun p => 3 * (t p).val / 4) x ↔
      ContDiffAt ℝ ∞ (fun p => (t p).val) x := by
    constructor
    · intro h
      have eq : (fun p => (t p).val) = fun p => 4 * (3 * (t p).val / 4) / 3 := by
        funext p; ring
      rw [eq]
      exact (contDiffAt_const.mul h).div_const 3
    · intro h; exact (contDiffAt_const.mul h).div_const 4
  cases i with
  | first | second => exact h₁
  | third =>
    change ContDiffAt ℝ ∞ (fun p => 1 + (t p).val⁻¹) x ↔ _
    constructor
    · intro h
      have hi : ContDiffAt ℝ ∞ (fun p => (t p).val⁻¹) x := by
        simpa only [add_sub_cancel_left] using h.sub (contDiffAt_const (c := (1 : ℝ)))
      have hinv : ContDiffAt ℝ ∞ (fun p => ((t p).val⁻¹)⁻¹) x :=
        hi.inv (inv_ne_zero (t x).property.1.ne')
      simpa only [inv_inv] using hinv
    · intro h; exact contDiffAt_const.add (h.inv (t x).property.1.ne')

private theorem smooth_orient (i : Port) (u : Model₃ → T) :
    ContDiffAt ℝ ∞ (fun p => phase (orient i (u p))) x ↔
      ContDiffAt ℝ ∞ (fun p => phase (u p)) x := by
  have rotate (v : Model₃ → T) (w : T) (h : ContDiffAt ℝ ∞ (fun p => phase (v p)) x) :
      ContDiffAt ℝ ∞ (fun p => phase (v p + w)) x := by
    simp only [phase_add]
    exact h.mul contDiffAt_const
  have flip (v : Model₃ → T) (h : ContDiffAt ℝ ∞ (fun p => phase (v p)) x) :
      ContDiffAt ℝ ∞ (fun p => phase (-v p)) x := by
    have eq (p : Model₃) : phase (-v p) = (phase (v p))⁻¹ := by
      simpa using phase_zsmul (-1) (v p)
    simp only [eq]
    exact h.inv (norm_pos_iff.mp (by rw [phase_norm]; norm_num))
  cases i with
  | first | second =>
    let c : T := ((1/2 : ℝ) : T)
    change ContDiffAt ℝ ∞ (fun p => phase (u p + c)) x ↔ _
    exact ⟨fun h => by simpa using rotate (fun p => u p + c) (-c) h, rotate u c⟩
  | third =>
    change ContDiffAt ℝ ∞ (fun p => phase (-u p)) x ↔ _
    exact ⟨fun h => by simpa using flip (fun p => -u p) h, flip u⟩

theorem smooth_polar (i : Port) (u : Model₃ → T) (t : Model₃ → Band) :
    ContDiffAt ℝ ∞ (fun p => ((radialChart i (t p)).val : ℂ) * phase (orient i (u p))) x ↔
      ContDiffAt ℝ ∞ (fun p => (t p).val) x ∧ ContDiffAt ℝ ∞ (fun p => phase (u p)) x := by
  rw [split_polar (fun p => (radialChart i (t p)).val) (fun p => orient i (u p))
    (fun p => (radialChart i (t p)).property.1), smooth_radialChart, smooth_orient]

theorem smooth_disk (u : Model₃ → T) (t : Model₃ → Band) :
    ContDiffAt ℝ ∞ (fun p => ((t p).val : ℂ) * phase (u p)) x ↔
      ContDiffAt ℝ ∞ (fun p => (t p).val) x ∧ ContDiffAt ℝ ∞ (fun p => phase (u p)) x :=
  split_polar (fun p => (t p).val) u (fun p => (t p).property.1)

end S4Undecidability.FilledSpace

end
