module

public import S4Undecidability.SurgeryPolar

/-! # Removing disjoint framed core circles from the initial four-manifold -/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed

open Set Topology

/-- Subdivide an ambient path into pieces lying in the center or in a single
side. Move each subdivision point outside the center into the corresponding
overlap. This need not be continuous: the new path is built one piece at a time.
No local path connectivity of the ambient space is required. -/
theorem connected_center {X ι : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {U : Set X} {V : ι → Set X} (ou : IsOpen U) (ov : ∀ i, IsOpen (V i))
    (cover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i) (apart : Pairwise fun i j => Disjoint (V i) (V j))
    (joint : ∀ i, IsPathConnected (U ∩ V i)) : IsPathConnected U := by
  have lift (y : X) : ∃ z ∈ U, (y ∈ U → z = y) ∧ ∀ i, y ∈ V i → z ∈ V i := by
    by_cases h : y ∈ U
    · exact ⟨y,h,fun _ => rfl,fun _ hy => hy⟩
    obtain ⟨i,hi⟩ := (cover y).resolve_left h
    obtain ⟨z,hz,hz'⟩ := (joint i).nonempty
    refine ⟨z,hz,fun hy => (h hy).elim,?_⟩
    intro j hj
    have e : i = j := by
      by_contra ne
      exact disjoint_left.mp (apart ne) hi hj
    rwa [← e]
  choose r hr fix stay using lift
  refine ⟨r (Classical.arbitrary X), hr _, ?_⟩
  generalize hx : r (Classical.arbitrary X) = x
  have hxu : x ∈ U := hx ▸ hr _
  intro y hy
  let p := PathConnectedSpace.somePath x y
  let W : Option ι → Set X := (Option.elim · U V)
  have op : ∀ i, IsOpen (W i)
    | none => ou
    | some i => ov i
  have cov : ∀ a, ∃ i, a ∈ W i := by
    intro a
    rcases cover a with ha | ⟨i,ha⟩
    · exact ⟨none,ha⟩
    · exact ⟨some i,ha⟩
  obtain ⟨t,h₀,mono,⟨n,hn⟩,ht⟩ :=
    OAI.AlgebraicTopology.VanKampen.Parallel.partition op cov p.toContinuousMap
  have step (j : ℕ) : JoinedIn U (r (p (t j))) (r (p (t (j+1)))) := by
    obtain ⟨i,hi⟩ := ht j
    have hle := mono (Nat.le_succ j)
    have hl : p (t j) ∈ W i := hi (left_mem_Icc.mpr hle)
    have hh : p (t (j+1)) ∈ W i := hi (right_mem_Icc.mpr hle)
    cases i with
    | none =>
      rw [fix _ hl, fix _ hh]
      exact ⟨(OAI.AlgebraicTopology.VanKampen.segmentPath _ _).map p.continuous,
        fun a => hi (OAI.AlgebraicTopology.VanKampen.segmentPath_within hle a)⟩
    | some i =>
      exact ((joint i).joinedIn _ ⟨hr _,stay _ i hl⟩ _ ⟨hr _,stay _ i hh⟩).mono inter_subset_left
  have all (j : ℕ) : JoinedIn U x (r (p (t j))) := by
    induction j with
    | zero => rw [h₀,p.source,fix x hxu]; exact JoinedIn.refl hxu
    | succ j ih => exact ih.trans (step j)
  simpa only [hn,p.target,fix y hy] using all n

structure Tubes (Y : Type) [TopologicalSpace Y] where
  tube : Six.Idx → Collar.Old → Y
  embedding : ∀ i, IsOpenEmbedding (tube i)
  apart : Pairwise fun i j => Disjoint (range (tube i)) (range (tube j))

namespace Tubes

variable {Y : Type} [TopologicalSpace Y] (d : Tubes Y)

def outside : Set Y := {y | ∀ i p, d.tube i p = y → p.2.val ≠ 0}

theorem tube_mem (i : Six.Idx) (p : Collar.Old) :
    d.tube i p ∈ d.outside ↔ p.2.val ≠ 0 := by
  constructor
  · exact fun h => h i p rfl
  · intro h j q e
    by_cases he : i = j
    · subst j
      rwa [(d.embedding i).injective e]
    · exact (disjoint_left.mp (d.apart he) (mem_range_self p) ⟨q,e⟩).elim

def core (i : Six.Idx) (t : Solid.T) : Y :=
  d.tube i (t, ⟨0,Metric.mem_ball_self (by norm_num)⟩)

theorem open_outside [T2Space Y] : IsOpen d.outside := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  have e : d.outside = (⋃ i, range (d.core i))ᶜ := by
    ext x
    constructor
    · intro h hx
      obtain ⟨i,t,ht⟩ := mem_iUnion.mp hx
      exact h i (t,⟨0,Metric.mem_ball_self (by norm_num)⟩) ht rfl
    · intro h i p hx hp
      apply h
      refine mem_iUnion.mpr ⟨i,p.1,?_⟩
      rw [← hx]
      apply congrArg (d.tube i)
      exact Prod.ext rfl (Subtype.ext hp.symm)
  rw [e]
  refine (isClosed_iUnion_of_finite fun i => (isCompact_range ?_).isClosed).isOpen_compl
  exact (d.embedding i).continuous.comp (continuous_id.prodMk continuous_const)

theorem cover (x : Y) : x ∈ d.outside ∨ ∃ i, x ∈ range (d.tube i) := by
  by_cases h : ∃ i, x ∈ range (d.tube i)
  · exact .inr h
  · exact .inl fun i p e => (h ⟨i,p,e⟩).elim

theorem overlap (i : Six.Idx) :
    d.outside ∩ range (d.tube i) = range (d.tube i ∘ old) := by
  ext x
  constructor
  · rintro ⟨hx,p,rfl⟩
    obtain ⟨z,rfl⟩ := (range_old p).mpr ((d.tube_mem i p).mp hx)
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(d.tube_mem i (old z)).mpr ((range_old _).mp (mem_range_self _)),_,rfl⟩

theorem connected_outside [T2Space Y] [PathConnectedSpace Y] : PathConnectedSpace d.outside := by
  have := overlap_connected
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply connected_center d.open_outside (fun i => (d.embedding i).isOpen_range) d.cover d.apart
  intro i
  rw [d.overlap]
  exact isPathConnected_range ((d.embedding i).continuous.comp open_old.continuous)

end Tubes

end S4Undecidability.Framed

end
