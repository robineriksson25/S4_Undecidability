module

public import S4Undecidability.ConnectedSum

/-!
# Shrinking overlapping frames while preserving their parametrized cores

Only the core circles need to be disjoint initially. This argument uses
compactness of the circle, not a Riemannian metric on the ambient space.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed

open Collar Set Topology

variable {Y : Type} [TopologicalSpace Y]

theorem neighborhoods [T2Space Y] {I : Type} [Finite I] (K : I → Set Y)
    (compact : ∀ i, IsCompact (K i)) (apart : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : I → Set Y, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  have pair (i j : I) : ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧
      (i ≠ j → Disjoint U V) := by
    by_cases h : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun e => (e h).elim⟩
    obtain ⟨U,V,ou,ov,hu,hv,hd⟩ := generalized_tube_lemma (compact i) (compact j)
      isClosed_diagonal.isOpen_compl (by
        rintro ⟨x,y⟩ ⟨hx,hy⟩ e
        change x = y at e
        exact disjoint_left.mp (apart h) hx (e.symm ▸ hy))
    exact ⟨U,V,ou,ov,hu,hv,fun _ => disjoint_left.mpr fun x hx hy =>
      hd (show (x,x) ∈ U ×ˢ V from ⟨hx,hy⟩) rfl⟩
  choose U V ou ov hu hv hd using pair
  refine ⟨fun i => ⋂ j, U i j ∩ V j i, fun i => isOpen_iInter_of_finite
    (fun j => (ou i j).inter (ov j i)), fun i => subset_iInter fun j =>
    subset_inter (hu i j) (hv j i), ?_⟩
  intro i j h
  exact (hd i j h).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

def shrink (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (p : Ball 3) : Ball 3 :=
  ⟨r • p.val, mem_ball_zero_iff.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp p.property)).trans_le hr')⟩

theorem shrink_open (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : IsOpenEmbedding (shrink r hr hr') := by
  have h : IsOpenEmbedding (Subtype.val : Ball 3 → Spheres.E 3) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  exact (h.of_comp_iff _).mp ((Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp h)

theorem shrink_with (f : Old → Y) (hf : IsOpenEmbedding f) (U : Set Y) (ho : IsOpen U)
    (P : (Old → Y) → Prop)
    (stable : ∀ r hr hr', P (f ∘ Prod.map (id : Solid.T → Solid.T) (shrink r hr hr')))
    (hu : ∀ x, f (Tubes.axis x) ∈ U) :
    ∃ g : Old → Y, IsOpenEmbedding g ∧ range g ⊆ U ∧ P g ∧ ∀ x, g (Tubes.axis x) = f (Tubes.axis x) := by
  let z : Ball 3 := ⟨0,Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨A,B,_,hb,ha,hz,h⟩ := generalized_tube_lemma (isCompact_univ (X := Solid.T))
    (isCompact_singleton (x := z)) (ho.preimage hf.continuous) (by
      rintro ⟨x,y⟩ ⟨_,hy⟩
      obtain rfl : y = z := hy
      exact hu x)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hb.mem_nhds (hz (mem_singleton z)))
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  let g := Prod.map (id : Solid.T → Solid.T) (shrink r hr hr')
  refine ⟨f ∘ g,hf.comp ((Homeomorph.refl Solid.T).isOpenEmbedding.prodMap
    (shrink_open r hr hr')),?_,stable r hr hr',?_⟩
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    apply h
    refine ⟨ha (mem_univ x),he ?_⟩
    change dist (r • y.val) (0 : Spheres.E 3) < ε
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp y.property)).trans_le (min_le_left _ _)
  · intro x
    apply congrArg f
    exact Prod.ext rfl (Subtype.ext (smul_zero r))

theorem shrink_into (f : Old → Y) (hf : IsOpenEmbedding f) (U : Set Y) (ho : IsOpen U)
    (hu : ∀ x, f (Tubes.axis x) ∈ U) :
    ∃ g : Old → Y, IsOpenEmbedding g ∧ range g ⊆ U ∧ ∀ x, g (Tubes.axis x) = f (Tubes.axis x) := by
  obtain ⟨g,hg,sub,_,eq⟩ := shrink_with f hf U ho (fun _ => True) (fun _ _ _ => trivial) hu
  exact ⟨g,hg,sub,eq⟩

/-- An individual frame is a product chart extending the specified circle. -/
def HasFrame (c : C(Solid.T,Y)) : Prop :=
  ∃ f : Old → Y, IsOpenEmbedding f ∧ ∀ x, f (Tubes.axis x) = c x

theorem simultaneous [T2Space Y] (c : Six.Idx → C(Solid.T,Y))
    (fr : ∀ i, HasFrame (c i))
    (apart : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ d : Tubes Y, ∀ i, d.circle i = c i := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  obtain ⟨U,ho,hu,hd⟩ := neighborhoods (fun i => range (c i))
    (fun i => isCompact_range (c i).continuous) apart
  choose f hf he using fr
  choose g hg sub eq using fun i => shrink_into (f i) (hf i) (U i) (ho i)
    (fun x => hu i ⟨x,(he i x).symm⟩)
  exact ⟨⟨g,hg,fun i j h => (hd h).mono (sub i) (sub j)⟩,
    fun i => ContinuousMap.ext fun x => (eq i x).trans (he i x)⟩

/-- A one-circle general-position problem. The class P can, for example,
impose smoothness on the previously constructed circles. -/
def Avoidance (P : C(Solid.T,Y) → Prop) : Prop :=
  ∀ (f : C(Solid.T,Y)) (s : Finset C(Solid.T,Y)), (∀ g ∈ s, P g) →
    ∃ c, P c ∧ f.Homotopic c ∧ ∀ g ∈ s, Disjoint (range c) (range g)

theorem disjoint_family {I : Type} [Finite I] {P : C(Solid.T,Y) → Prop}
    (avoid : Avoidance P) (f : I → C(Solid.T,Y)) :
    ∃ c : I → C(Solid.T,Y), (∀ i, P (c i) ∧ (f i).Homotopic (c i)) ∧
      Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ c : I → C(Solid.T,Y),
      (∀ i ∈ s, P (c i) ∧ (f i).Homotopic (c i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (range (c i)) (range (c j)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,hd⟩ := ih
      obtain ⟨g,hg,ht,ha⟩ := avoid (f i) (s.image c) (by
        intro u hu
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
        exact (hc j hj).1)
      let k := Function.update c i g
      have here : k i = g := Function.update_self ..
      have old (j) (hj : j ∈ s) : k j = c j :=
        Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
      refine ⟨k,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [here]; exact ⟨hg,ht⟩
        · rw [old j hj]; exact hc j hj
      · intro j hj l hl ne
        rcases Finset.mem_insert.mp hj with ej | hj' <;>
          rcases Finset.mem_insert.mp hl with el | hl'
        · exact (ne (ej.trans el.symm)).elim
        · rw [ej,here,old l hl']; exact ha _ (Finset.mem_image_of_mem c hl')
        · rw [el,old j hj',here]; exact (ha _ (Finset.mem_image_of_mem c hj')).symm
        · rw [old j hj',old l hl']; exact hd j hj' l hl' ne
  obtain ⟨c,hc,hd⟩ := aux Finset.univ
  exact ⟨c,fun i => hc i (Finset.mem_univ _),
    fun i j => hd i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

theorem approximation [T2Space Y] {P : C(Solid.T,Y) → Prop}
    (avoid : Avoidance P) (frame : ∀ c, P c → HasFrame c) : FramedApproximation Y := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  intro f
  obtain ⟨c,hc,hd⟩ := disjoint_family avoid f
  obtain ⟨d,h⟩ := simultaneous c (fun i => frame _ (hc i).1) hd
  exact ⟨d,fun i => by rw [h]; exact (hc i).2⟩

end S4Undecidability.Framed

end
