module

public import S4Undecidability.Oriented
import Mathlib.Tactic.Linarith

/-!
# Open torus collars at the three ends

The solid disk radius tends to zero at each missing point and at infinity.
On a distinguished slice the full transition homeomorphism therefore
restricts to the oriented circle coordinates used to read the slopes.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.EndChart

open Solid Plane Cuffs Pants Polar Oriented Attaching

def finiteRadius : Band ≃ₜ Radius .first where
  toFun t := ⟨3 * t.val / 4, by
    change 0 < 3 * t.val / 4 ∧ 3 * t.val / 4 < 3/4
    constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun r := ⟨4 * r.val / 3, by
    have hr : r.val < 3/4 := r.property.2
    constructor <;> linarith [r.property.1]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv r := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def infiniteRadius : Band ≃ₜ Radius .third where
  toFun t := ⟨1 + t.val⁻¹, by
    have ht : 1 < t.val⁻¹ := (one_lt_inv₀ t.property.1).mpr t.property.2
    change 0 < 1 + t.val⁻¹ ∧ 2 < 1 + t.val⁻¹
    constructor <;> linarith⟩
  invFun r := ⟨(r.val - 1)⁻¹, by
    have hr : 2 < r.val := r.property.2
    have h : 1 < r.val - 1 := by linarith
    have hp : 0 < r.val - 1 := by linarith
    exact ⟨inv_pos.mpr hp, (inv_lt_one₀ hp).mpr h⟩⟩
  left_inv t := by apply Subtype.ext; simp
  right_inv r := by apply Subtype.ext; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_subtypeVal.inv₀ (fun t => t.property.1.ne'))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.inv₀ (by fun_prop)
    intro r
    have hr : 2 < r.val := r.property.2
    linarith

def radialChart : (i : Port) → Band ≃ₜ Radius i
  | .first | .second => finiteRadius
  | .third => infiniteRadius

def height (i : Port) : Band := (radialChart i).symm (level i)

theorem height_eq (i : Port) : (height i).val = (match i with | .third => 1/2 | _ => 2/3) := by
  cases i
  · change 4 * (1/2 : ℝ) / 3 = 2/3; norm_num
  · change 4 * (1/2 : ℝ) / 3 = 2/3; norm_num
  · change ((3 : ℝ) - 1)⁻¹ = 1/2; norm_num

def reorder : Overlap ≃ₜ Torus × Band where
  toFun x := ((x.1,x.2.1),x.2.2)
  invFun x := (x.1.1,x.1.2,x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def regroup (i : Port) : Torus × Radius i ≃ₜ (T × Radius i) × T where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Longitude, meridian and disk radius to surface point and fiber. -/
def attach (m : MatrixData) (i : Port) : Overlap ≃ₜ (↥(restrict (annulus i)) × T) :=
  reorder.trans (((glue m).prodCongr (radialChart i)).trans
    ((regroup i).trans ((orientedChart i).prodCongr (Homeomorph.refl T))))

theorem attach_slice (m : MatrixData) (i : Port) (x : Torus) :
    ((attach m i (x.1,x.2,height i)).1.val, (attach m i (x.1,x.2,height i)).2) =
      (around i (glue m x).1, (glue m x).2) := by
  change ((orientedChart i ((glue m x).1,radialChart i (height i))).val, (glue m x).2) = _
  rw [height, Homeomorph.apply_symm_apply]
  rfl

end S4Undecidability.EndChart

end
