module

public import S4Undecidability.OpenStar

/-!
# Gluing disjoint open ends to a dependent family of open pieces

As in OpenStar, but the arm spaces need not have the same type.
Use one representative for every point: keep the whole central piece
and only the points of each side outside its overlap. The final topology
for the chart maps gives the expected open embeddings without assuming
any separation properties of the glued space.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.DependentStar

open Set Topology OAI.AlgebraicTopology.VanKampen

variable {I A : Type} {B : I → Type} {E : Type}
  [TopologicalSpace A] [∀ i, TopologicalSpace (B i)] [TopologicalSpace E]

structure Data (I A : Type) (B : I → Type) (E : Type) [TopologicalSpace A]
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace E] where
  left : I → E → A
  right : ∀ i, E → B i
  open_left : ∀ i, IsOpenEmbedding (left i)
  open_right : ∀ i, IsOpenEmbedding (right i)
  apart : Pairwise fun i j => Disjoint (range (left i)) (range (left j))

namespace Data

variable (D : Data I A B E)

inductive Space (D : Data I A B E) where
  | central (x : A)
  | extra (i : I) (y : B i) (hy : y ∉ range (D.right i))

def mid : A → D.Space := Space.central

open Classical in
def side (i : I) (y : B i) : D.Space :=
  if h : y ∈ range (D.right i) then D.mid (D.left i h.choose) else .extra i y h

theorem seam (i : I) (x : E) : D.side i (D.right i x) = D.mid (D.left i x) := by
  have h : D.right i x ∈ range (D.right i) := mem_range_self x
  rw [side, dite_eq_left h, (D.open_right i).injective h.choose_spec]

theorem mid_inj : Function.Injective D.mid := by
  intro a b h
  exact Space.central.inj h

theorem crosses (i : I) (x : A) (y : B i) :
    D.mid x = D.side i y ↔ ∃ z, D.left i z = x ∧ D.right i z = y := by
  constructor
  · intro h
    by_cases hy : y ∈ range (D.right i)
    · obtain ⟨z,rfl⟩ := hy
      rw [seam] at h
      exact ⟨z,D.mid_inj h.symm,rfl⟩
    · rw [side, dite_eq_right hy] at h
      cases h
  · rintro ⟨z,rfl,rfl⟩
    exact (D.seam i z).symm

theorem sides {i j : I} {x : B i} {y : B j} (h : D.side i x = D.side j y) :
    i = j ∧ HEq x y := by
  by_cases hx : x ∈ range (D.right i)
  · obtain ⟨z,rfl⟩ := hx
    rw [seam, crosses] at h
    obtain ⟨w,hw,rfl⟩ := h
    have hij : i = j := by
      by_contra ne
      exact disjoint_left.mp (D.apart ne) (mem_range_self z) ⟨w,hw⟩
    subst j
    rw [(D.open_left i).injective hw]
    exact ⟨rfl,HEq.rfl⟩
  · rw [side, dite_eq_right hx, side] at h
    split at h <;> cases h
    exact ⟨rfl,HEq.rfl⟩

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
  have eq : D.side i ⁻¹' (D.mid '' s) = D.right i '' (D.left i ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨z,rfl,rfl⟩ := (D.crosses i x y).mp h
      exact ⟨z,hx,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,hz,(D.seam i z).symm⟩
  rw [eq]
  exact (D.open_right i).isOpenMap _ (hs.preimage (D.open_left i).continuous)

theorem side_open (i : I) : IsOpenEmbedding (D.side i) := by
  have inj : Function.Injective (D.side i) := fun _ _ h => eq_of_heq (D.sides h).2
  refine .of_continuous_injective_isOpenMap
    (continuous_def.mpr fun s hs => ((D.isOpen_iff s).mp hs).2 i) inj ?_
  intro s hs
  rw [D.isOpen_iff]
  constructor
  · have eq : D.mid ⁻¹' (D.side i '' s) = D.left i '' (D.right i ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨z,rfl,rfl⟩ := (D.crosses i x y).mp h.symm
        exact ⟨z,hy,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,hz,D.seam i z⟩
    rw [eq]
    exact (D.open_left i).isOpenMap _ (hs.preimage (D.open_right i).continuous)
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

/-- It suffices to separate points in the center from the extra points of
each arm by rectangles avoiding the graph of the gluing map. -/
theorem hausdorff [T2Space A] [∀ i, T2Space (B i)]
    (sep : ∀ i (x : A) (y : B i), y ∉ range (D.right i) →
      ∃ (U : Set A) (V : Set (B i)), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
        ∀ z, D.left i z ∈ U → D.right i z ∉ V) : T2Space D.Space := by
  have mixed (i : I) (x : A) (y : B i) (hy : y ∉ range (D.right i)) :
      ∃ U V : Set D.Space, IsOpen U ∧ IsOpen V ∧ D.mid x ∈ U ∧
        Space.extra i y hy ∈ V ∧ Disjoint U V := by
    obtain ⟨u,v,hu,hv,hx,hv',h⟩ := sep i x y hy
    have e : D.side i y = .extra i y hy := by rw [side, dite_eq_right hy]
    refine ⟨_,_, D.mid_open.isOpenMap _ hu,(D.side_open i).isOpenMap _ hv,
      mem_image_of_mem _ hx,⟨y,hv',e⟩,disjoint_left.mpr ?_⟩
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
    obtain ⟨z,rfl,rfl⟩ := (D.crosses i a b).mp hb'.symm
    exact h z ha hb
  constructor
  rintro (x | ⟨i,x,hx⟩) (y | ⟨j,y,hy⟩) ne
  · exact separated_by_isOpenEmbedding D.mid_open (fun e => ne (congrArg D.mid e))
  · exact mixed j x y hy
  · obtain ⟨u,v,hu,hv,hy,hx',hd⟩ := mixed i y x hx
    exact ⟨v,u,hv,hu,hx',hy,hd.symm⟩
  · have ex : D.side i x = .extra i x hx := by rw [side, dite_eq_right hx]
    have ey : D.side j y = .extra j y hy := by rw [side, dite_eq_right hy]
    rw [← ex, ← ey] at ne ⊢
    by_cases h : i = j
    · subst j
      exact separated_by_isOpenEmbedding (D.side_open i) (fun e => ne (congrArg (D.side i) e))
    · refine ⟨_,_,(D.side_open i).isOpen_range, (D.side_open j).isOpen_range,
        mem_range_self _,mem_range_self _,disjoint_left.mpr ?_⟩
      rintro _ ⟨_,rfl⟩ ⟨_,e⟩
      exact h (D.sides e.symm).1

open TopologicalSpace

/-- Countably many second-countable pieces give a second-countable gluing. -/
theorem secondCountable [Countable I] [SecondCountableTopology A]
    [∀ i, SecondCountableTopology (B i)] : SecondCountableTopology D.Space := by
  let U : Option I → Set D.Space
    | none => range D.mid
    | some i => range (D.side i)
  let sc : ∀ i, SecondCountableTopology (U i)
    | none => D.centerChart.secondCountableTopology
    | some i => (D.sideChart i).secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
  · rintro (_|i)
    · exact D.mid_open.isOpen_range
    · exact (D.side_open i).isOpen_range
  · apply eq_univ_of_forall
    rintro (x | ⟨i,y,h⟩)
    · exact mem_iUnion.mpr ⟨none,x,rfl⟩
    · refine mem_iUnion.mpr ⟨some i,y,?_⟩
      rw [side, dite_eq_right h]

variable [PathConnectedSpace A] [∀ i, PathConnectedSpace (B i)] [PathConnectedSpace E]

def cover (a : A) (b : ∀ i, B i) (z : E) : StarCover I Unit D.Space := by
  letI ca := D.centerChart.symm.pathConnectedSpace
  letI cb (i : I) := (D.sideChart i).symm.pathConnectedSpace
  letI ce (i : I) := (D.edgeChart i).symm.pathConnectedSpace
  refine
    { U := range D.mid
      V := fun i => range (D.side i)
      E := fun i _ => range (D.edge i)
      center := ⟨_,mem_range_self a⟩
      sideBasepoint := fun i => ⟨_,mem_range_self (b i)⟩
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

end S4Undecidability.DependentStar

end
