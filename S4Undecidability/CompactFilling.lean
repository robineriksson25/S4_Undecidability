module

public import S4Undecidability.FilledSpace
import Mathlib.Tactic.Linarith

/-!
# Compactness of the three fillings (Peng, Lemma 3.1)

Trim the central surface at the oriented circles (radii 1/2, 1/2, 3).
The removed ends are in the images of three closed subdisks of radius
2/3 in the side charts. All four compact pieces include their boundary.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Pants Attaching EndChart Peripheral Plane Cuffs Topology Set Polar

def trimmed : Set E := {p |
  1/2 ≤ ‖vec .first p‖ ∧ 1/2 ≤ ‖vec .second p‖ ∧ ‖vec .third p‖ ≤ 3}

theorem trimmed_sub : trimmed ⊆ domain := by
  rw [domain_eq]
  intro p hp
  rintro (h | h)
  · change p = (-1,0) at h
    subst p
    have he : vec .first (-1,0) = 0 := by apply Complex.ext <;> norm_num [vec, Cuffs.center]
    have he' := hp.1
    rw [he, norm_zero] at he'
    norm_num at he'
  · change p = (1,0) at h
    subst p
    have he : vec .second (1,0) = 0 := by apply Complex.ext <;> norm_num [vec, Cuffs.center]
    have he' := hp.2.1
    rw [he, norm_zero] at he'
    norm_num at he'

theorem compact_trimmed : IsCompact trimmed := by
  have hclosed : IsClosed trimmed :=
    (isClosed_le continuous_const (continuous_vec .first).norm).inter
      ((isClosed_le continuous_const (continuous_vec .second).norm).inter
        (isClosed_le (continuous_vec .third).norm continuous_const))
  apply ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).prod
    (isCompact_Icc (a := (-3 : ℝ)) (b := 3))).of_isClosed_subset hclosed
  rintro ⟨x,y⟩ hp
  have h := hp.2.2
  have h' : distSq .third (x,y) ≤ 3^2 := by
    rw [← norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  simp only [distSq, Cuffs.center, sub_zero] at h'
  exact ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
    ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩

def smallDisk : Set Disk := Subtype.val ⁻¹' Metric.closedBall (0 : Spheres.E 2) (2/3)

theorem compact_smallDisk : IsCompact smallDisk := by
  rw [smallDisk, IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · exact isCompact_closedBall _ _
  · intro x hx
    exact ⟨⟨x,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num))⟩,rfl⟩

theorem compact_center : IsCompact (Plane.restrict trimmed ×ˢ (univ : Set T)) := by
  apply IsCompact.prod _ isCompact_univ
  rw [Plane.restrict, IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · exact compact_trimmed
  · exact fun x hx => ⟨⟨x,trimmed_sub hx⟩,rfl⟩

def deep (i : Port) (r : ℝ) : Prop := match i with
  | .first | .second => r < 1/2
  | .third => 3 < r

theorem deep_end (p : Surface) (hp : p.val ∉ trimmed) : ∃ i, deep i ‖vec i p.val‖ := by
  by_cases h₁ : 1/2 ≤ ‖vec .first p.val‖
  · by_cases h₂ : 1/2 ≤ ‖vec .second p.val‖
    · exact ⟨.third,lt_of_not_ge (fun h => hp ⟨h₁,h₂,h⟩)⟩
    · exact ⟨.second,lt_of_not_ge h₂⟩
  · exact ⟨.first,lt_of_not_ge h₁⟩

theorem deep_mem (p : Surface) (i : Port) (hp : deep i ‖vec i p.val‖) :
    p.val ∈ annulus i := by
  have pos : 0 < ‖vec i p.val‖ := by
    apply norm_pos_iff.mpr
    intro e
    have hx : p.val.1 = Cuffs.center i := sub_eq_zero.mp (congrArg Complex.re e)
    have hy : p.val.2 = 0 := congrArg Complex.im e
    rcases p.property with a | b
    · cases i with
      | first => exact a.1 hx
      | second => exact a.2 hx
      | third => rw [e,norm_zero] at hp; norm_num [deep] at hp
    · exact b hy
  rw [mem_iff]
  refine ⟨pos, ?_⟩
  cases i <;> simp only [deep] at hp ⊢ <;> linarith

theorem deep_small (i : Port) (t : Band) (h : deep i (radialChart i t).val) :
    t.val ≤ 2/3 := by
  cases i with
  | first | second =>
    change 3 * t.val / 4 < 1/2 at h
    linarith
  | third =>
    change 3 < 1 + t.val⁻¹ at h
    have ht : 2 < t.val⁻¹ := by linarith
    have hb := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2) t.property.1).mp ht
    norm_num at hb
    linarith

theorem collar_radius (m : MatrixData) (i : Port) (x : Overlap) :
    ‖vec i (left m i x).1.val‖ = (radialChart i x.2.2).val :=
  Polar.chart_radius i (Oriented.orient i (glue m (x.1,x.2.1)).1, radialChart i x.2.2)

theorem disk_radius (x : Overlap) : ‖(right x).2.val‖ = x.2.2.val :=
  norm_toDisk ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) x.2.1, x.2.2)

variable (m : Port → MatrixData)

theorem covered_end (p : Base) (hp : p.1.val ∉ trimmed) :
    (data m).mid p ∈ ⋃ i, (data m).side i '' ((univ : Set T) ×ˢ smallDisk) := by
  obtain ⟨i,hi⟩ := deep_end p.1 hp
  obtain ⟨x,hx⟩ := (attach (m i) i).surjective (⟨p.1,deep_mem p.1 i hi⟩, p.2)
  have hl : left (m i) i x = p := by
    change Prod.map Subtype.val id (attach (m i) i x) = _
    rw [hx]; rfl
  rw [← hl, collar_radius] at hi
  apply mem_iUnion.mpr
  refine ⟨i,right x,⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩,?_⟩
  · rw [disk_radius]
    exact deep_small i _ hi
  · rw [← hl]
    exact (data m).seam i x

theorem missing_zero (y : Interior) (hy : y ∉ range right) : y.2.val = 0 := by
  by_contra h
  obtain ⟨x,hx⟩ := diskChart.surjective ⟨y.2,h⟩
  apply hy
  refine ⟨(y.1,x),Prod.ext rfl ?_⟩
  exact congrArg Subtype.val hx

theorem compact_cover :
    (data m).mid '' (Plane.restrict trimmed ×ˢ (univ : Set T)) ∪
      (⋃ i, (data m).side i '' ((univ : Set T) ×ˢ smallDisk)) = univ := by
  apply eq_univ_of_forall
  rintro (p | ⟨i,y,hy⟩)
  · by_cases h : p.1.val ∈ trimmed
    · exact .inl ⟨p,⟨h,mem_univ _⟩,rfl⟩
    · exact .inr (covered_end m p h)
  · refine .inr (mem_iUnion.mpr ⟨i,y,⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩,?_⟩)
    · rw [missing_zero y hy, norm_zero]
      norm_num
    · rw [OpenStar.Data.side, dite_eq_right hy]

/-- Compactness holds independently of the matrices of the three fillings. -/
theorem compact : CompactSpace (Space m) := by
  let : Finite Port := Finite.of_surjective
    (fun i : Fin 3 => ![Port.first,Port.second,Port.third] i) (by
      rintro (_ | _ | _)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩)
  apply isCompact_univ_iff.mp
  rw [← compact_cover m]
  exact (compact_center.image (data m).mid_open.continuous).union
    (isCompact_iUnion fun i => (isCompact_univ.prod compact_smallDisk).image
      ((data m).side_open i).continuous)

end S4Undecidability.FilledSpace

end
