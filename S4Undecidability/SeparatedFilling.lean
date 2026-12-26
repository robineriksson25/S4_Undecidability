module

public import S4Undecidability.FilledSpace
import Mathlib.Tactic.Ring

/-!
# Hausdorff separation for the three fillings

For a central point and a core point, the radial equation on the gluing
locus fails. Its nonzero set is open in the product of the two charts,
so a rectangle in this set gives disjoint open neighborhoods downstairs.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Pants Attaching EndChart Peripheral Plane Cuffs Topology Set

def radialError (i : Port) (p : Base × Interior) : ℝ :=
  let r := ‖Polar.vec i p.1.1.val‖
  let t := ‖p.2.2.val‖
  match i with
  | .first | .second => 4 * r - 3 * t
  | .third => (r - 1) * t - 1

theorem continuous_radialError (i : Port) : Continuous (radialError i) := by
  have hc (j : Port) : Continuous fun p : Base × Interior => ‖Polar.vec j p.1.1.val‖ :=
    ((Polar.continuous_vec j).comp (by fun_prop : Continuous fun p : Base × Interior =>
      p.1.1.val)).norm
  cases i <;> unfold radialError <;> fun_prop

theorem radialError_seam (m : MatrixData) (i : Port) (z : Overlap) :
    radialError i (left m i z, right z) = 0 := by
  have hr : ‖Polar.vec i (left m i z).1.val‖ = (radialChart i z.2.2).val :=
    Polar.chart_radius i (Oriented.orient i (glue m (z.1,z.2.1)).1, radialChart i z.2.2)
  have ht : ‖(right z).2.val‖ = z.2.2.val :=
    norm_toDisk ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) z.2.1,z.2.2)
  simp only [radialError, hr, ht]
  cases i
  · change 4 * (3 * z.2.2.val / 4) - 3 * z.2.2.val = 0
    ring
  · change 4 * (3 * z.2.2.val / 4) - 3 * z.2.2.val = 0
    ring
  · change (1 + z.2.2.val⁻¹ - 1) * z.2.2.val - 1 = 0
    rw [add_sub_cancel_left, inv_mul_cancel₀ z.2.2.property.1.ne', sub_self]

theorem core_zero (y : Interior) (hy : y ∉ range right) : y.2.val = 0 := by
  by_contra h
  let a : punctured := ⟨y.2,h⟩
  apply hy
  refine ⟨(y.1,diskChart.symm a), Prod.ext rfl ?_⟩
  exact congrArg Subtype.val (diskChart.apply_symm_apply a)

theorem radialError_core (i : Port) (x : Base) (y : Interior) (hy : y ∉ range right) :
    radialError i (x,y) ≠ 0 := by
  have hp : x.1.val ∉ ({(-1,0),(1,0)} : Set Plane.E) :=
    (Set.ext_iff.mp domain_eq x.1.val).mp x.1.property
  have ne (j : Port) (hj : j ≠ .third) : ‖Polar.vec j x.1.val‖ ≠ 0 := by
    intro h
    have e := norm_eq_zero.mp h
    have he : x.1.val = (Cuffs.center j,0) :=
      Prod.ext (sub_eq_zero.mp (congrArg Complex.re e)) (congrArg Complex.im e)
    apply hp
    rw [he]
    cases j <;> first | contradiction | simp [Cuffs.center]
  cases i
  · simp [radialError,core_zero y hy,ne .first (by intro h; cases h)]
  · simp [radialError,core_zero y hy,ne .second (by intro h; cases h)]
  · simp [radialError,core_zero y hy]

variable (m : Port → MatrixData)

theorem separate_core (i : Port) (x : Base) (y : Interior) (hy : y ∉ range right) :
    ∃ U V : Set (Space m), IsOpen U ∧ IsOpen V ∧ (data m).mid x ∈ U ∧
      (data m).side i y ∈ V ∧ Disjoint U V := by
  have ho : IsOpen {p | radialError i p ≠ 0} :=
    isOpen_ne_fun (continuous_radialError i) continuous_const
  obtain ⟨u,v,hu,hv,hx,hy',h⟩ := isOpen_prod_iff.mp ho x y (radialError_core i x y hy)
  refine ⟨_,_,(data m).mid_open.isOpenMap _ hu, ((data m).side_open i).isOpenMap _ hv,
    mem_image_of_mem _ hx, mem_image_of_mem _ hy', disjoint_left.mpr ?_⟩
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
  obtain ⟨z,rfl,rfl⟩ := ((data m).crosses i a b).mp hb'.symm
  exact h (mk_mem_prod ha hb) (radialError_seam (m i) i z)

/-- The separation proof is independent of the choice of unimodular gluing matrices. -/
theorem hausdorff : T2Space (Space m) := by
  constructor
  rintro (x | ⟨i,x,hx⟩) (y | ⟨j,y,hy⟩) ne
  · exact separated_by_isOpenEmbedding (data m).mid_open (fun e => ne (congrArg (data m).mid e))
  · have e := separate_core m j x y hy
    rw [OpenStar.Data.side, dite_eq_right hy] at e
    exact e
  · obtain ⟨u,v,hu,hv,hy,hx',hd⟩ := separate_core m i y x hx
    rw [OpenStar.Data.side, dite_eq_right hx] at hx'
    exact ⟨v,u,hv,hu,hx',hy,hd.symm⟩
  · have ex : (data m).side i x = .extra i x hx := by rw [OpenStar.Data.side, dite_eq_right hx]
    have ey : (data m).side j y = .extra j y hy := by rw [OpenStar.Data.side, dite_eq_right hy]
    rw [← ex, ← ey] at ne ⊢
    by_cases h : i = j
    · subst j
      exact separated_by_isOpenEmbedding ((data m).side_open i)
        (fun e => ne (congrArg ((data m).side i) e))
    · refine ⟨_,_,((data m).side_open i).isOpen_range, ((data m).side_open j).isOpen_range,
        mem_range_self _,mem_range_self _,disjoint_left.mpr ?_⟩
      rintro _ ⟨_,rfl⟩ ⟨_,e⟩
      exact h ((data m).sides e.symm).1

end S4Undecidability.FilledSpace

end
