module

public import S4Undecidability.ManifoldFilling
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Smoothness of angular coordinates

A continuous local real lift of a smooth phase is smooth. Centering the
phase at the point of interest keeps the logarithm off the branch cut.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Real
open scoped ContDiff Topology

def phase (u : T) : ℂ := (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) u : Circle)

theorem phase_norm (u : T) : ‖phase u‖ = 1 := Circle.norm_coe _

theorem phase_add (u v : T) : phase (u + v) = phase u * phase v := by
  simp only [phase, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add, Circle.coe_mul]

theorem phase_zsmul (n : ℤ) (u : T) : phase (n • u) = phase u ^ n := by
  simp only [phase, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem phase_real (t : ℝ) :
    phase (t : T) = Complex.exp ((↑(2 * π * t) : ℂ) * Complex.I) := by
  rw [phase, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem phase_smooth {x : Model₃} {f : Model₃ → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun p => phase (f p : T)) x := by
  simp only [phase_real]
  have h : ContDiffAt ℝ ∞ (fun p => (↑(2 * π * f p) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul hf)
  exact (h.mul contDiffAt_const).cexp

theorem phase_lift {x : Model₃} {f : Model₃ → ℝ} (hf : ContinuousAt f x)
    (hs : ContDiffAt ℝ ∞ (fun p => phase (f p : T)) x) : ContDiffAt ℝ ∞ f x := by
  let g (p : Model₃) := phase ((f p - f x : ℝ) : T)
  have hg : ContDiffAt ℝ ∞ g x := by
    have eq : g = fun p => phase (f p : T) * phase ((-f x : ℝ) : T) := by
      funext p
      rw [← phase_add, ← AddCircle.coe_add, ← sub_eq_add_neg]
    rw [eq]
    exact hs.mul contDiffAt_const
  have h1 : g x ∈ Complex.slitPlane := by
    rw [show g x = _ from phase_real (f x - f x)]
    simp [Complex.slitPlane]
  have hl : ContDiffAt ℝ ∞ (fun p => Complex.log (g p)) x :=
    ((Complex.contDiffAt_log h1).restrict_scalars ℝ).comp x hg
  have him : ContDiffAt ℝ ∞ (fun p => (Complex.log (g p)).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hl
  have h : ContDiffAt ℝ ∞ (fun p => (Complex.log (g p)).im / (2 * π) + f x) x :=
    (him.div_const _).add contDiffAt_const
  apply h.congr_of_eventuallyEq
  have ht : ContinuousAt (fun p => 2 * π * (f p - f x)) x :=
    continuousAt_const.mul (hf.sub continuousAt_const)
  have hb : ∀ᶠ p in 𝓝 x, 2 * π * (f p - f x) ∈ Set.Ioo (-π) π :=
    ht (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [hb] with p hp
  have he : (Complex.log (g p)).im = 2 * π * (f p - f x) := by
    rw [show g p = _ from phase_real (f p - f x), Complex.log_exp]
    · simp
    · simpa using hp.1
    · simpa using hp.2.le
  rw [he, mul_div_cancel_left₀ _ (by positivity : 2 * π ≠ 0), sub_add_cancel]

end S4Undecidability.FilledSpace

end
