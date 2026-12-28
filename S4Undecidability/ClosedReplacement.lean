module

public import S4Undecidability.CutPaste

/-!
# The space after simultaneous framed circle surgery is closed

Trim all old tubes at radius 1/2 and cover the missing part by the images of
the closed new subtubes of radius 1/2. For Hausdorffness we can shrink the
radius further: the old closed subtube is compact, so its complement is
open, and the gluing preserves radius on the common collar.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed.Tubes

open Set Topology Collar

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (d : Tubes Y)

def subdisk (n : ℕ) (r : ℝ) : Set (Ball n) :=
  Subtype.val ⁻¹' Metric.closedBall (0 : Spheres.E n) r

theorem compact_subdisk (n : ℕ) {r : ℝ} (h : r < 1) : IsCompact (subdisk n r) := by
  rw [subdisk, IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · exact isCompact_closedBall _ _
  · intro x hx
    exact ⟨⟨x,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt h)⟩,rfl⟩

def trimmed : Set Y := (⋃ i, d.tube i '' {p | ‖p.2.val‖ < 1/2})ᶜ

omit [T2Space Y] in
theorem trimmed_subset : d.trimmed ⊆ d.outside := by
  intro y hy i p h e
  apply hy
  exact mem_iUnion.mpr ⟨i,p,by change ‖p.2.val‖ < 1/2; rw [e, norm_zero]; norm_num,h⟩

omit [T2Space Y] in
theorem compact_trimmed [CompactSpace Y] :
    IsCompact ((Subtype.val : d.outside → Y) ⁻¹' d.trimmed) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · apply IsClosed.isCompact
    apply IsOpen.isClosed_compl
    apply isOpen_iUnion
    intro i
    exact (d.embedding i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  · intro y hy
    exact ⟨⟨y, d.trimmed_subset hy⟩,rfl⟩

theorem compact_cover :
    d.data.mid '' ((Subtype.val : d.outside → Y) ⁻¹' d.trimmed) ∪
      (⋃ i, d.data.side i '' (subdisk 2 (1/2) ×ˢ (univ : Set (Spheres.Sphere 2)))) = univ := by
  apply eq_univ_of_forall
  rintro (p | ⟨i,y,hy⟩)
  · by_cases hp : p.val ∈ d.trimmed
    · exact .inl ⟨p,hp,rfl⟩
    · obtain ⟨i,q,hq,eq⟩ := mem_iUnion.mp (not_not.mp hp)
      obtain ⟨z,rfl⟩ := (range_old q).mpr (p.property i q eq)
      have hz : d.data.left i z = p := Subtype.ext ((d.left_val i z).trans eq)
      change ‖(old z).2.val‖ < 1/2 at hq
      refine .inr (mem_iUnion.mpr ⟨i,fresh z,⟨mem_closedBall_zero_iff.mpr ?_,mem_univ _⟩,?_⟩)
      · rw [fresh_norm, ← old_norm]; exact hq.le
      · exact (d.data.seam i z).trans (congrArg d.data.mid hz)
  · have h : y.1.val = 0 := by
      by_contra ne
      exact hy ((range_fresh y).mpr ne)
    refine .inr (mem_iUnion.mpr ⟨i,y,⟨mem_closedBall_zero_iff.mpr ?_,mem_univ _⟩,?_⟩)
    · rw [h,norm_zero]; norm_num
    · rw [OpenStar.Data.side, dite_eq_right hy]

theorem compact [CompactSpace Y] : CompactSpace d.Space := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  apply isCompact_univ_iff.mp
  rw [← d.compact_cover]
  exact (d.compact_trimmed.image d.data.mid_open.continuous).union
    (isCompact_iUnion fun i => ((compact_subdisk 2 (by norm_num : (1/2 : ℝ) < 1)).prod
      isCompact_univ).image (d.data.side_open i).continuous)

omit [T2Space Y] in
theorem avoid (i : Six.Idx) (x : d.outside) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      x.val ∉ d.tube i '' ((univ : Set Solid.T) ×ˢ subdisk 3 r) := by
  by_cases h : x.val ∈ range (d.tube i)
  · obtain ⟨p,hp⟩ := h
    have pos := norm_pos_iff.mpr (x.property i p hp)
    obtain ⟨r,hr,hr'⟩ := exists_between pos
    refine ⟨r,hr,hr'.trans (mem_ball_zero_iff.mp p.2.property),?_⟩
    rintro ⟨q,hq,e⟩
    have eq := (d.embedding i).injective (e.trans hp.symm)
    subst q
    exact hr'.not_ge (mem_closedBall_zero_iff.mp hq.2)
  · exact ⟨1/2,by norm_num,by norm_num,fun ⟨p,_,e⟩ => h ⟨p,e⟩⟩

theorem separate_core (i : Six.Idx) (x : d.outside) (y : New) (hy : y ∉ range fresh) :
    ∃ U V : Set d.Space, IsOpen U ∧ IsOpen V ∧ d.data.mid x ∈ U ∧
      d.data.side i y ∈ V ∧ Disjoint U V := by
  obtain ⟨r,hr,hr',hx⟩ := d.avoid i x
  let K := d.tube i '' ((univ : Set Solid.T) ×ˢ subdisk 3 r)
  have hc : IsClosed K := ((isCompact_univ.prod (compact_subdisk 3 hr')).image
    (d.embedding i).continuous).isClosed
  have ho : IsOpen {p : New | ‖p.1.val‖ < r} := isOpen_lt (by fun_prop) continuous_const
  have h : y.1.val = 0 := by
    by_contra ne
    exact hy ((range_fresh y).mpr ne)
  refine ⟨_,_,d.data.mid_open.isOpenMap _ (hc.isOpen_compl.preimage continuous_subtypeVal),
    (d.data.side_open i).isOpenMap _ ho,mem_image_of_mem _ hx,mem_image_of_mem _ ?_,
    disjoint_left.mpr ?_⟩
  · change ‖y.1.val‖ < r
    rwa [h,norm_zero]
  · rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
    obtain ⟨z,rfl,rfl⟩ := (d.data.crosses i a b).mp hb'.symm
    change ‖(fresh z).1.val‖ < r at hb
    apply ha
    refine ⟨old z,⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩,(d.left_val i z).symm⟩
    rw [old_norm, ← fresh_norm]
    exact hb.le

theorem hausdorff : T2Space d.Space := by
  constructor
  rintro (x | ⟨i,x,hx⟩) (y | ⟨j,y,hy⟩) ne
  · exact separated_by_isOpenEmbedding d.data.mid_open (fun e => ne (congrArg d.data.mid e))
  · have e := d.separate_core j x y hy
    rw [OpenStar.Data.side, dite_eq_right hy] at e
    exact e
  · obtain ⟨u,v,hu,hv,hy,hx',hd⟩ := d.separate_core i y x hx
    rw [OpenStar.Data.side, dite_eq_right hx] at hx'
    exact ⟨v,u,hv,hu,hx',hy,hd.symm⟩
  · have ex : d.data.side i x = .extra i x hx := by rw [OpenStar.Data.side, dite_eq_right hx]
    have ey : d.data.side j y = .extra j y hy := by rw [OpenStar.Data.side, dite_eq_right hy]
    rw [← ex, ← ey] at ne ⊢
    by_cases h : i = j
    · subst j
      exact separated_by_isOpenEmbedding (d.data.side_open i)
        (fun e => ne (congrArg (d.data.side i) e))
    · refine ⟨_,_,(d.data.side_open i).isOpen_range, (d.data.side_open j).isOpen_range,
        mem_range_self _,mem_range_self _,disjoint_left.mpr ?_⟩
      rintro _ ⟨_,rfl⟩ ⟨_,e⟩
      exact h (d.data.sides e.symm).1

open TopologicalSpace

theorem secondCountable [SecondCountableTopology Y] : SecondCountableTopology d.Space := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  let U : Option Six.Idx → Set d.Space
    | none => range d.data.mid
    | some i => range (d.data.side i)
  let sc : ∀ i, SecondCountableTopology (U i)
    | none => d.data.centerChart.secondCountableTopology
    | some i => (d.data.sideChart i).secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
  · rintro (_|i)
    · exact d.data.mid_open.isOpen_range
    · exact (d.data.side_open i).isOpen_range
  · apply eq_univ_of_forall
    rintro (x | ⟨i,y,hy⟩)
    · exact mem_iUnion.mpr ⟨none,x,rfl⟩
    · apply mem_iUnion.mpr
      refine ⟨some i,y,?_⟩
      change d.data.side i y = _
      rw [OpenStar.Data.side, dite_eq_right hy]

end S4Undecidability.Framed.Tubes

end
