module

public import S4Undecidability.SmallCharts
public import S4Undecidability.SurgeryPolar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth transition on the common punctured tube

The old chart records a phase and a vector in B³, the new chart a
vector in B² and a direction on S². The same positive radius can be
recovered smoothly from either vector on the common overlap.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Collar Framed
open scoped ContDiff

def oldPlot (u : E → Old) (x : E) : Prop :=
  ContDiffAt ℝ ∞ (fun t => FilledSpace.phase (u t).1) x ∧
  ContDiffAt ℝ ∞ (fun t => (u t).2.val) x

private theorem split_radius {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : E) (r : E → ℝ) (u : E → F) (hr : ∀ t, 0 < r t) (hu : ∀ t, ‖u t‖ = 1) :
    ContDiffAt ℝ ∞ (fun t => r t • u t) x ↔ ContDiffAt ℝ ∞ r x ∧ ContDiffAt ℝ ∞ u x := by
  constructor
  · intro h
    have length (t : E) : ‖r t • u t‖ = r t := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (hr t)]
    have smooth := h.norm ℝ (norm_pos_iff.mp ((hr x).trans_eq (length x).symm))
    simp only [length] at smooth
    refine ⟨smooth,?_⟩
    have scale := (smooth.inv (hr x).ne').smul h
    change ContDiffAt ℝ ∞ (fun t => (r t)⁻¹ • r t • u t) x at scale
    simpa only [inv_smul_smul₀ (hr _).ne'] using scale
  · exact fun ⟨a,b⟩ => a.smul b

theorem transition (z : E → Overlap) (x : E) :
    oldPlot (old ∘ z) x ↔ ContDiffAt ℝ ∞ (fun t => (fresh (z t)).1.val) x ∧
      ContDiffAt ℝ ∞ (fun t => (fresh (z t)).2.val) x := by
  let r (t : E) := (z t).2.2.val
  let phase (t : E) := FilledSpace.phase (z t).1
  let dir (t : E) := (z t).2.1.val
  have pos (t : E) : 0 < r t := (z t).2.2.property.1
  have unit (t : E) : ‖dir t‖ = 1 := mem_sphere_zero_iff_norm.mp (z t).2.1.property
  have disk : ContDiffAt ℝ ∞ (fun t => (fresh (z t)).1.val) x ↔
      ContDiffAt ℝ ∞ (fun t => r t • phase t) x := by
    change ContDiffAt ℝ ∞ (fun t => FilledSpace.iso (r t • phase t)) x ↔ _
    constructor
    · intro h
      have h' := FilledSpace.iso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x h
      simpa only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply] using h'
    · intro h
      exact FilledSpace.iso.toContinuousLinearEquiv.contDiff.contDiffAt.comp x h
  rw [disk, split_radius x r phase pos (fun _ => FilledSpace.phase_norm _)]
  change ContDiffAt ℝ ∞ phase x ∧ ContDiffAt ℝ ∞ (fun t => r t • dir t) x ↔
    _ ∧ ContDiffAt ℝ ∞ dir x
  rw [split_radius x r dir pos unit]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨b,a⟩,c⟩,fun ⟨⟨b,a⟩,c⟩ => ⟨a,b,c⟩⟩

end S4Undecidability.SmoothSurgery

end
