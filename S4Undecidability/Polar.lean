module

public import S4Undecidability.Cuffs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

/-!
# Polar charts on the three ends

The two finite ends use 0 < r < 3/4; the end at infinity uses 2 < r.
Parameterize the full ends, not just their selected boundary circles.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Polar

open Plane Cuffs Pants

def interval (i : Port) : Set ℝ := {r | 0 < r ∧ match i with
  | .first | .second => r < 3/4
  | .third => 2 < r}

abbrev Radius (i : Port) := ↥(interval i)

def vec (i : Port) (x : E) : ℂ := ⟨x.1 - center i, x.2⟩

theorem norm_sq (i : Port) (x : E) : ‖vec i x‖^2 = distSq i x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [vec, distSq, sq]

theorem mem_iff (i : Port) (x : E) : x ∈ annulus i ↔ ‖vec i x‖ ∈ interval i := by
  have nn := norm_nonneg (vec i x)
  cases i <;> simp only [annulus, interval, Set.mem_ofPred_eq, ← norm_sq] <;>
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> nlinarith

def radial (i : Port) (x : annulus i) : Radius i := ⟨_, (mem_iff i x).mp x.property⟩

def direction (i : Port) (x : annulus i) : Circle :=
  ⟨‖vec i x‖⁻¹ • vec i x, by
    have h : 0 < ‖vec i x‖ := (radial i x).property.1
    change ‖vec i x‖⁻¹ • vec i x ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
      inv_mul_cancel₀ h.ne']⟩

def fromPolar (i : Port) (x : Circle × Radius i) : E :=
  (center i + x.2.val * (x.1 : ℂ).re, x.2.val * (x.1 : ℂ).im)

theorem vec_polar (i : Port) (x : Circle × Radius i) :
    vec i (fromPolar i x) = x.2.val • (x.1 : ℂ) := by
  apply Complex.ext <;> simp [vec, fromPolar]

theorem norm_polar (i : Port) (x : Circle × Radius i) :
    ‖vec i (fromPolar i x)‖ = x.2.val := by
  rw [vec_polar, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos x.2.property.1]

theorem fromPolar_mem (i : Port) (x : Circle × Radius i) : fromPolar i x ∈ annulus i := by
  rw [mem_iff, norm_polar]
  exact x.2.property

theorem continuous_vec (i : Port) : Continuous (vec i) := by
  have he : vec i = fun x : E => ((x.1 - center i : ℝ) : ℂ) + x.2 * Complex.I := by
    funext x; apply Complex.ext <;> simp [vec]
  rw [he]; fun_prop

def polar (i : Port) : Circle × Radius i ≃ₜ ↥(annulus i) where
  toFun x := ⟨_,fromPolar_mem i x⟩
  invFun x := (direction i x, radial i x)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖vec i (fromPolar i x)‖⁻¹ • vec i (fromPolar i x) = (x.1 : ℂ)
      rw [norm_polar, vec_polar, inv_smul_smul₀ x.2.property.1.ne']
    · exact Subtype.ext (norm_polar i x)
  right_inv x := by
    have h : 0 < ‖vec i x‖ := (radial i x).property.1
    have e : vec i (fromPolar i (direction i x,radial i x)) = vec i x := by
      rw [vec_polar]
      exact smul_inv_smul₀ h.ne' _
    apply Subtype.ext
    exact Prod.ext (sub_left_inj.mp (congrArg Complex.re e)) (congrArg Complex.im e)
  continuous_toFun := by unfold fromPolar; fun_prop
  continuous_invFun := by
    have hc := (continuous_vec i).comp
      (continuous_subtypeVal : Continuous (fun x : annulus i => x.val))
    have hn : ∀ x : annulus i, ‖vec i x‖ ≠ 0 := fun x => (radial i x).property.1.ne'
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (hc.norm.inv₀ hn).smul hc
    · apply Continuous.subtype_mk
      exact hc.norm

/-- Polar end coordinates with angular period 1, as in the gluing maps. -/
def chart (i : Port) : Solid.T × Radius i ≃ₜ ↥(restrict (annulus i)) :=
  ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).prodCongr
    (Homeomorph.refl _)).trans ((polar i).trans (unwrap _ (annulus_sub i)).symm)

theorem chart_radius (i : Port) (x : Solid.T × Radius i) :
    ‖vec i (chart i x).val.val‖ = x.2.val :=
  norm_polar i ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) x.1,x.2)

end S4Undecidability.Polar

end
