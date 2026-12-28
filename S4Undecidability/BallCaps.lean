module

public import S4Undecidability.Exterior

/-!
# Puncturing a manifold in disjoint four-ball charts

The complement of the chart centers is open and path-connected. The original
space is the union of this complement and the balls, meeting in spherical
necks. These are the cap covers used in the connected-sum calculation.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SumGeometry

open Collar Puncture Set Topology OAI.AlgebraicTopology.VanKampen

structure Balls (I X : Type) [TopologicalSpace X] where
  ball : I → Ball 4 → X
  embedding : ∀ i, IsOpenEmbedding (ball i)
  apart : Pairwise fun i j => Disjoint (range (ball i)) (range (ball j))

def zero : Ball 4 := ⟨0,Metric.mem_ball_self (by norm_num)⟩

abbrev puncturedBall : Set (Ball 4) := {y | y.val ≠ 0}

def radial (u : Neck) : Spheres.E 4 := u.2.val • u.1.val

theorem radial_norm (u : Neck) : ‖radial u‖ = u.2.val := by
  rw [radial, norm_smul, mem_sphere_zero_iff_norm.mp u.1.property, mul_one,
    Real.norm_eq_abs, abs_of_pos u.2.property.1]

def direction (y : puncturedBall) : Spheres.Sphere 3 :=
  ⟨‖y.val.val‖⁻¹ • y.val.val, by
    have hp : 0 < ‖y.val.val‖ := norm_pos_iff.mpr y.property
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']⟩

def length (y : puncturedBall) : Solid.Band :=
  ⟨‖y.val.val‖, norm_pos_iff.mpr y.property, mem_ball_zero_iff.mp y.val.property⟩

def ballPolar : Neck ≃ₜ ↥puncturedBall where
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

def polar : Neck → Ball 4 := Subtype.val ∘ ballPolar

theorem norm_polar (z : Neck) : ‖(polar z).val‖ = z.2.val := radial_norm z

theorem open_polar : IsOpenEmbedding polar := by
  have ho : IsOpen puncturedBall := isOpen_ne_fun continuous_subtypeVal continuous_const
  exact ho.isOpenEmbedding_subtypeVal.comp ballPolar.isOpenEmbedding

theorem range_polar (p : Ball 4) : p ∈ range polar ↔ p ≠ zero := by
  constructor
  · rintro ⟨z,rfl⟩ h
    exact (ballPolar z).property (congrArg Subtype.val h)
  · intro h
    obtain ⟨z,hz⟩ := ballPolar.surjective ⟨p,fun e => h (Subtype.ext e)⟩
    exact ⟨z,congrArg Subtype.val hz⟩

namespace Balls

variable {I X : Type} [TopologicalSpace X] (d : Balls I X)

def outside : Set X := (range fun i => d.ball i zero)ᶜ

theorem ball_mem (i : I) (p : Ball 4) : d.ball i p ∈ d.outside ↔ p ≠ zero := by
  constructor
  · rintro h rfl
    exact h ⟨i,rfl⟩
  · rintro h ⟨j,e⟩
    by_cases he : i = j
    · subst j
      exact h ((d.embedding i).injective e.symm)
    · exact disjoint_left.mp (d.apart he) (mem_range_self p) ⟨zero,e⟩

def neck (i : I) (z : Neck) : d.outside :=
  ⟨d.ball i (polar z), (d.ball_mem i _).mpr ((range_polar _).mp (mem_range_self z))⟩

theorem open_outside [Finite I] [T2Space X] : IsOpen d.outside :=
  (finite_range (fun i => d.ball i zero)).isClosed.isOpen_compl

theorem open_neck [Finite I] [T2Space X] (i : I) : IsOpenEmbedding (d.neck i) :=
  (d.open_outside.isOpenEmbedding_subtypeVal.of_comp_iff _).mp ((d.embedding i).comp open_polar)

theorem covered (x : X) : x ∈ d.outside ∨ ∃ i, x ∈ range (d.ball i) := by
  by_cases h : x ∈ d.outside
  · exact Or.inl h
  · obtain ⟨i,rfl⟩ := not_not.mp h
    exact Or.inr ⟨i,zero,rfl⟩

theorem overlap (i : I) : d.outside ∩ range (d.ball i) = range (d.ball i ∘ polar) := by
  ext x
  constructor
  · rintro ⟨hx,p,rfl⟩
    obtain ⟨z,rfl⟩ := (range_polar p).mpr ((d.ball_mem i p).mp hx)
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(d.neck i z).property,_,rfl⟩

variable [Finite I] [T2Space X] [PathConnectedSpace X]

theorem connected_outside : PathConnectedSpace d.outside := by
  have := neck_sc
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply Framed.connected_center d.open_outside (fun i => (d.embedding i).isOpen_range)
    d.covered d.apart
  intro i
  rw [d.overlap]
  exact isPathConnected_range ((d.embedding i).continuous.comp open_polar.continuous)

def cover : StarCover I Unit X := by
  let := d.connected_outside
  let := ball_contractible 4
  let := neck_sc
  let side (i : I) := (d.embedding i).toIsEmbedding.toHomeomorph.pathConnectedSpace
  let joint (i : I) := ((d.embedding i).comp open_polar).toIsEmbedding.toHomeomorph.pathConnectedSpace
  refine
    { U := d.outside
      V := fun i => range (d.ball i)
      E := fun i _ => range (d.ball i ∘ polar)
      center := Classical.arbitrary d.outside
      sideBasepoint := fun _ => ⟨_,mem_range_self zero⟩
      overlapBasepoint := fun _ _ => ⟨_,mem_range_self (Classical.arbitrary Neck)⟩
      overlap_subset_left := ?_
      overlap_subset_right := fun _ _ => range_comp_subset_range _ _
      common := ?_
      cover := d.covered
      disjoint_sides := d.apart
      disjoint_overlaps := fun _ _ _ h => (h (Subsingleton.elim _ _)).elim
      openU := d.open_outside
      openV := fun i => (d.embedding i).isOpen_range
      openE := fun i _ => ((d.embedding i).comp open_polar).isOpen_range
      connU := d.connected_outside
      connV := side
      connE := fun i _ => joint i
      preferred := ()
      leftPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧
      rightPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧ }
  · rintro i _ _ ⟨z,rfl⟩
    exact (d.neck i z).property
  · intro x i hx hy
    exact ⟨(),(d.overlap i) ▸ (show x ∈ d.outside ∩ range (d.ball i) from ⟨hx,hy⟩)⟩

def caps : Caps d.cover where
  cap i := (d.embedding i).toIsEmbedding.toHomeomorph.symm
  neck i := ((d.embedding i).comp open_polar).toIsEmbedding.toHomeomorph.symm

end Balls

end S4Undecidability.SumGeometry

end
