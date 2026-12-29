module

public import S4Undecidability.JoinBalls
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth collar reversal on punctured four-balls

The neck identification leaves the unit direction fixed and replaces
radius t by 1−t. In Euclidean coordinates this is a single smooth formula
away from the center. Mathlib's smooth unit-ball parametrization allows
all of Euclidean space to be used as a chart domain.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SumGeometry

open scoped ContDiff

def turn (x : Spheres.E 4) := ((1 - ‖x‖) / ‖x‖) • x

theorem turn_polar (z : Puncture.Neck) :
    turn (polar z).val = (polar (SumGeometry.flip z)).val := by
  rw [turn, norm_polar]
  change ((1 - z.2.val) / z.2.val) • z.2.val • z.1.val = (1 - z.2.val) • z.1.val
  rw [smul_smul, div_mul_cancel₀ _ z.2.property.1.ne']

theorem smooth_turn {x : Spheres.E 4} (hx : x ≠ 0) : ContDiffAt ℝ ∞ turn x := by
  have hn : ContDiffAt ℝ ∞ (fun y : Spheres.E 4 => ‖y‖) x :=
    contDiffAt_id.norm ℝ hx
  exact ((contDiffAt_const.sub hn).div hn (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

def compress : Spheres.E 4 ≃ₜ Collar.Ball 4 := Homeomorph.unitBall

theorem smooth_compress : ContDiff ℝ ∞ (fun x => (compress x).val) :=
  Homeomorph.contDiff_unitBall

def expand : Spheres.E 4 → Spheres.E 4 := OpenPartialHomeomorph.univUnitBall.symm

theorem expand_compress (x : Spheres.E 4) : expand (compress x).val = x :=
  compress.symm_apply_apply x

theorem smooth_expand (y : Collar.Ball 4) : ContDiffAt ℝ ∞ expand y.val :=
  OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
    (Metric.isOpen_ball.mem_nhds y.property)

end S4Undecidability.SumGeometry

end
