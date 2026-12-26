module

public import S4Undecidability.Gluing

/-!
# Gluing disjoint open ends to a family of open pieces

Use one representative for every point: keep the whole central piece
and only the points of each side outside its overlap. The final topology
for the chart maps gives the expected open embeddings without assuming
any separation properties of the glued space.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.OpenStar

open Set Topology OAI.AlgebraicTopology.VanKampen

variable {I A B E : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]

structure Data (I A B E : Type) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] where
  left : I → E → A
  right : E → B
  open_left : ∀ i, IsOpenEmbedding (left i)
  open_right : IsOpenEmbedding right
  apart : Pairwise fun i j => Disjoint (range (left i)) (range (left j))

namespace Data

variable (D : Data I A B E)

inductive Space (D : Data I A B E) where
  | central (x : A)
  | extra (i : I) (y : B) (hy : y ∉ range D.right)

def mid : A → D.Space := Space.central

open Classical in
def side (i : I) (y : B) : D.Space :=
  if h : y ∈ range D.right then D.mid (D.left i h.choose) else .extra i y h

theorem seam (i : I) (x : E) : D.side i (D.right x) = D.mid (D.left i x) := by
  have h : D.right x ∈ range D.right := mem_range_self x
  rw [side, dite_eq_left h, D.open_right.injective h.choose_spec]

theorem mid_inj : Function.Injective D.mid := by
  intro a b h
  exact Space.central.inj h

theorem crosses (i : I) (x : A) (y : B) :
    D.mid x = D.side i y ↔ ∃ z, D.left i z = x ∧ D.right z = y := by
  constructor
  · intro h
    by_cases hy : y ∈ range D.right
    · obtain ⟨z,rfl⟩ := hy
      rw [seam] at h
      exact ⟨z,D.mid_inj h.symm,rfl⟩
    · rw [side, dite_eq_right hy] at h
      cases h
  · rintro ⟨z,rfl,rfl⟩
    exact (D.seam i z).symm

theorem sides {i j : I} {x y : B} (h : D.side i x = D.side j y) : i = j ∧ x = y := by
  by_cases hx : x ∈ range D.right
  · obtain ⟨z,rfl⟩ := hx
    rw [seam, crosses] at h
    obtain ⟨w,hw,rfl⟩ := h
    have hij : i = j := by
      by_contra ne
      exact disjoint_left.mp (D.apart ne) (mem_range_self z) ⟨w,hw⟩
    subst j
    rw [(D.open_left i).injective hw]
    exact ⟨rfl,rfl⟩
  · rw [side, dite_eq_right hx, side] at h
    split at h <;> cases h
    exact ⟨rfl,rfl⟩

instance topology : TopologicalSpace D.Space where
  IsOpen s := IsOpen (D.mid ⁻¹' s) ∧ ∀ i, IsOpen (D.side i ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, fun _ => isOpen_univ⟩
  isOpen_inter _ _ hs ht := ⟨hs.1.inter ht.1, fun i => (hs.2 i).inter (ht.2 i)⟩
  isOpen_sUnion s hs := by
    rw [sUnion_eq_biUnion]
    constructor
    · simp only [preimage_iUnion]
      exact isOpen_biUnion fun t ht => (hs t ht).1
    · intro i
      simp only [preimage_iUnion]
      exact isOpen_biUnion fun t ht => (hs t ht).2 i

theorem isOpen_iff (s : Set D.Space) :
    IsOpen s ↔ IsOpen (D.mid ⁻¹' s) ∧ ∀ i, IsOpen (D.side i ⁻¹' s) := Iff.rfl

theorem mid_open : IsOpenEmbedding D.mid := by
  refine .of_continuous_injective_isOpenMap
    (continuous_def.mpr fun s hs => ((D.isOpen_iff s).mp hs).1) D.mid_inj ?_
  intro s hs
  rw [D.isOpen_iff, preimage_image_eq _ D.mid_inj]
  refine ⟨hs,fun i => ?_⟩
  have eq : D.side i ⁻¹' (D.mid '' s) = D.right '' (D.left i ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨z,rfl,rfl⟩ := (D.crosses i x y).mp h
      exact ⟨z,hx,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,hz,(D.seam i z).symm⟩
  rw [eq]
  exact D.open_right.isOpenMap _ (hs.preimage (D.open_left i).continuous)

theorem side_open (i : I) : IsOpenEmbedding (D.side i) := by
  have inj : Function.Injective (D.side i) := fun _ _ h => (D.sides h).2
  refine .of_continuous_injective_isOpenMap
    (continuous_def.mpr fun s hs => ((D.isOpen_iff s).mp hs).2 i) inj ?_
  intro s hs
  rw [D.isOpen_iff]
  constructor
  · have eq : D.mid ⁻¹' (D.side i '' s) = D.left i '' (D.right ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨z,rfl,rfl⟩ := (D.crosses i x y).mp h.symm
        exact ⟨z,hy,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,hz,D.seam i z⟩
    rw [eq]
    exact (D.open_left i).isOpenMap _ (hs.preimage D.open_right.continuous)
  · intro j
    by_cases h : i = j
    · subst j; rwa [preimage_image_eq _ inj]
    · have eq : D.side j ⁻¹' (D.side i '' s) = ∅ :=
        eq_empty_of_forall_notMem fun _ ⟨_,_,e⟩ => h (D.sides e).1
      rw [eq]; exact isOpen_empty

def edge (i : I) := D.mid ∘ D.left i

theorem edge_open (i : I) : IsOpenEmbedding (D.edge i) := D.mid_open.comp (D.open_left i)

def centerChart := D.mid_open.toIsEmbedding.toHomeomorph.symm
def sideChart (i : I) := (D.side_open i).toIsEmbedding.toHomeomorph.symm
def edgeChart (i : I) := (D.edge_open i).toIsEmbedding.toHomeomorph.symm

variable [PathConnectedSpace A] [PathConnectedSpace B] [PathConnectedSpace E]

def cover (a : A) (b : B) (z : E) : StarCover I Unit D.Space := by
  letI ca := D.centerChart.symm.pathConnectedSpace
  letI cb (i : I) := (D.sideChart i).symm.pathConnectedSpace
  letI ce (i : I) := (D.edgeChart i).symm.pathConnectedSpace
  refine
    { U := range D.mid
      V := fun i => range (D.side i)
      E := fun i _ => range (D.edge i)
      center := ⟨_,mem_range_self a⟩
      sideBasepoint := fun _ => ⟨_,mem_range_self b⟩
      overlapBasepoint := fun _ _ => ⟨_,mem_range_self z⟩
      overlap_subset_left := fun _ _ => range_comp_subset_range _ _
      overlap_subset_right := ?_
      common := ?_
      cover := ?_
      disjoint_sides := ?_
      disjoint_overlaps := fun _ _ _ h => (h (Subsingleton.elim _ _)).elim
      openU := D.mid_open.isOpen_range
      openV := fun i => (D.side_open i).isOpen_range
      openE := fun i _ => (D.edge_open i).isOpen_range
      connU := ca
      connV := cb
      connE := fun i _ => ce i
      preferred := ()
      leftPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧
      rightPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧ }
  · rintro i _ _ ⟨x,rfl⟩
    exact ⟨_,D.seam i x⟩
  · rintro _ i ⟨x,rfl⟩ ⟨y,hy⟩
    obtain ⟨w,rfl,_⟩ := (D.crosses i x y).mp hy.symm
    exact ⟨(),w,rfl⟩
  · rintro (x | ⟨i,y,h⟩)
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨i,y,by rw [side,dite_eq_right h]⟩
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact ne (D.sides hy.symm).1

end Data

end S4Undecidability.OpenStar

end
