module

public import S4Undecidability.BallCaps
public import S4Undecidability.ClosedReplacement

/-!
# Compact truncations of punctured manifolds

Trim at half radius for compactness. For separation we can trim at any
strictly positive radius below one, since a closed subball has compact image.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SumGeometry

open Set Topology Puncture

def flip : Neck ≃ₜ Neck where
  toFun z := (z.1, ⟨1-z.2.val,sub_pos.mpr z.2.property.2,sub_lt_self _ z.2.property.1⟩)
  invFun z := (z.1, ⟨1-z.2.val,sub_pos.mpr z.2.property.2,sub_lt_self _ z.2.property.1⟩)
  left_inv z := Prod.ext rfl (Subtype.ext (sub_sub_cancel _ _))
  right_inv z := Prod.ext rfl (Subtype.ext (sub_sub_cancel _ _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem flip_flip (z : Neck) : flip (flip z) = z := flip.symm_apply_apply z

namespace Balls

variable {I X : Type} [TopologicalSpace X] (d : Balls I X)

def trimmed : Set d.outside :=
  Subtype.val ⁻¹' (⋃ i, d.ball i '' {p | ‖p.val‖ < 1/2})ᶜ

theorem compact_trimmed [CompactSpace X] : IsCompact d.trimmed := by
  rw [trimmed, IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · apply IsClosed.isCompact
    apply IsOpen.isClosed_compl
    exact isOpen_iUnion fun i => (d.embedding i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  · intro x hx
    refine ⟨⟨x,?_⟩,rfl⟩
    by_cases h : x ∈ d.outside
    · exact h
    exfalso
    apply hx
    obtain ⟨i,hi⟩ := not_not.mp h
    exact mem_iUnion.mpr ⟨i,zero,by change ‖(0 : Spheres.E 4)‖ < 1/2; norm_num,hi⟩

theorem small_of_not_trimmed (x : d.outside) (h : x ∉ d.trimmed) :
    ∃ i z, d.neck i z = x ∧ z.2.val < 1/2 := by
  obtain ⟨i,p,hp,hx⟩ := mem_iUnion.mp (not_not.mp h)
  have hn := (d.ball_mem i p).mp (hx.symm ▸ x.property)
  obtain ⟨z,rfl⟩ := (range_polar p).mpr hn
  exact ⟨i,z,Subtype.ext hx,by rw [← norm_polar]; exact hp⟩

theorem neck_trimmed (i : I) (z : Neck) (h : 1/2 ≤ z.2.val) :
    d.neck i z ∈ d.trimmed := by
  intro hx
  obtain ⟨j,p,hp,he⟩ := mem_iUnion.mp hx
  change d.ball j p = d.ball i (polar z) at he
  by_cases hij : i = j
  · subst j
    rw [(d.embedding i).injective he] at hp
    exact (not_lt.mpr h) ((norm_polar z) ▸ (show ‖(polar z).val‖ < 1/2 from hp))
  exact disjoint_left.mp (d.apart hij) (mem_range_self (polar z)) ⟨p,he⟩

def beyond (i : I) (r : ℝ) : Set d.outside :=
  Subtype.val ⁻¹' (d.ball i '' Framed.Tubes.subdisk 4 r)ᶜ

theorem open_beyond [T2Space X] (i : I) {r : ℝ} (hr : r < 1) : IsOpen (d.beyond i r) :=
  ((Framed.Tubes.compact_subdisk 4 hr).image (d.embedding i).continuous).isClosed.isOpen_compl.preimage
    continuous_subtypeVal

theorem neck_beyond (i : I) (z : Neck) (r : ℝ) :
    d.neck i z ∈ d.beyond i r ↔ r < z.2.val := by
  change d.ball i (polar z) ∉ d.ball i '' Framed.Tubes.subdisk 4 r ↔ _
  constructor
  · intro hn
    by_contra! h
    exact hn ⟨polar z, mem_closedBall_zero_iff.mpr ((norm_polar z).trans_le h),rfl⟩
  · rintro h ⟨p,hp,e⟩
    rw [(d.embedding i).injective e] at hp
    exact h.not_ge ((norm_polar z).symm.trans_le (mem_closedBall_zero_iff.mp hp))

theorem far (i : I) (x : d.outside) (hx : x ∉ range (d.neck i)) (r : ℝ) :
    x ∈ d.beyond i r := by
  rintro ⟨p,_,he⟩
  have hn := (d.ball_mem i p).mp (he.symm ▸ x.property)
  obtain ⟨z,rfl⟩ := (range_polar p).mpr hn
  exact hx ⟨z,Subtype.ext he⟩

theorem clearance (i : I) (x : d.outside) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x ∈ d.beyond i r := by
  by_cases hx : x ∈ range (d.neck i)
  · obtain ⟨z,rfl⟩ := hx
    obtain ⟨r,hr,hz⟩ := exists_between z.2.property.1
    exact ⟨r,hr,hz.trans z.2.property.2,(d.neck_beyond i z r).mpr hz⟩
  exact ⟨1/2,by norm_num,by norm_num,d.far i x hx _⟩

end Balls
end S4Undecidability.SumGeometry

end
