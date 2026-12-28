module

public import S4Undecidability.Realization

/-!
# Common radial coordinates for circle surgery

The old model removes the circle core, the replacement removes its
two-sphere core. Both punctured models have the same radial coordinate.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed

open Collar Set Topology

abbrev puncturedBall : Set (Ball 3) := {y | y.val ≠ 0}

def radial (u : Band) : Spheres.E 3 := u.2.val • u.1.val

theorem radial_norm (u : Band) : ‖radial u‖ = u.2.val := by
  rw [radial, norm_smul, mem_sphere_zero_iff_norm.mp u.1.property, mul_one,
    Real.norm_eq_abs, abs_of_pos u.2.property.1]

def direction (y : puncturedBall) : Spheres.Sphere 2 :=
  ⟨‖y.val.val‖⁻¹ • y.val.val, by
    have hp : 0 < ‖y.val.val‖ := norm_pos_iff.mpr y.property
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']⟩

def length (y : puncturedBall) : Solid.Band :=
  ⟨‖y.val.val‖, norm_pos_iff.mpr y.property, mem_ball_zero_iff.mp y.val.property⟩

def ballPolar : Band ≃ₜ ↥puncturedBall where
  toFun u := ⟨⟨radial u, mem_ball_zero_iff.mpr ((radial_norm u).trans_lt u.2.property.2)⟩,
    norm_pos_iff.mp (u.2.property.1.trans_eq (radial_norm u).symm)⟩
  invFun y := (direction y, length y)
  left_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖radial u‖⁻¹ • radial u = u.1.val
      rw [radial_norm, radial, inv_smul_smul₀ u.2.property.1.ne']
    · exact Subtype.ext (radial_norm u)
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr y.property) _
  continuous_toFun := by unfold radial; fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have hn : ∀ y : puncturedBall, ‖y.val.val‖ ≠ 0 := fun y => norm_ne_zero_iff.mpr y.property
      exact (Continuous.inv₀ (by fun_prop) hn).smul (by fun_prop)
    · apply Continuous.subtype_mk; fun_prop

def old : Overlap → Old := Prod.map id (Subtype.val ∘ ballPolar)

theorem old_angle (z : Overlap) : (old z).1 = z.1 := rfl

theorem old_norm (z : Overlap) : ‖(old z).2.val‖ = z.2.2.val := radial_norm z.2

theorem open_old : IsOpenEmbedding old := by
  have ho : IsOpen puncturedBall := isOpen_ne_fun continuous_subtypeVal continuous_const
  exact (Homeomorph.refl Solid.T).isOpenEmbedding.prodMap
    (ho.isOpenEmbedding_subtypeVal.comp ballPolar.isOpenEmbedding)

theorem range_old (p : Old) : p ∈ range old ↔ p.2.val ≠ 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (ballPolar z.2).property
  · intro h
    obtain ⟨u,hu⟩ := ballPolar.surjective ⟨p.2,h⟩
    exact ⟨(p.1,u),Prod.ext rfl (congrArg Subtype.val hu)⟩

theorem overlap_connected : PathConnectedSpace Overlap := by
  have := band_sc
  infer_instance

def swap : Overlap ≃ₜ (Solid.T × Solid.Band) × Spheres.Sphere 2 where
  toFun z := ((z.1,z.2.2),z.2.1)
  invFun p := (p.1.1,p.2,p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def fresh : Overlap → New := Prod.map (Subtype.val ∘ FilledSpace.diskChart) id ∘ swap

theorem fresh_norm (z : Overlap) : ‖(fresh z).1.val‖ = z.2.2.val :=
  FilledSpace.norm_toDisk
    ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) z.1,z.2.2)

theorem open_fresh : IsOpenEmbedding fresh := by
  have ho : IsOpen FilledSpace.punctured := isOpen_ne_fun continuous_subtypeVal continuous_const
  exact ((ho.isOpenEmbedding_subtypeVal.comp FilledSpace.diskChart.isOpenEmbedding).prodMap
    (Homeomorph.refl (Spheres.Sphere 2)).isOpenEmbedding).comp swap.isOpenEmbedding

theorem range_fresh (p : New) : p ∈ range fresh ↔ p.1.val ≠ 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (FilledSpace.diskChart (z.1,z.2.2)).property
  · intro h
    obtain ⟨u,hu⟩ := FilledSpace.diskChart.surjective ⟨p.1,h⟩
    exact ⟨(u.1,p.2,u.2),Prod.ext (congrArg Subtype.val hu) rfl⟩

end S4Undecidability.Framed

end
