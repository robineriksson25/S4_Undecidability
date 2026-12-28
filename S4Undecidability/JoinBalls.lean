module

public import S4Undecidability.DependentStar
public import S4Undecidability.TrimmedBalls
import Mathlib.Tactic.Linarith

/-!
# Connected sum along a finite star of four-ball charts

A radius t in the center is glued to radius 1−t in an arm. This reversal
both separates nonidentified points and lets the closed half-necks cover
the glued space. The arm manifolds may have different underlying types.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SumGeometry

open Set Topology Puncture

variable {I A : Type} {B : I → Type} [TopologicalSpace A] [∀ i, TopologicalSpace (B i)]
  [Finite I] [T2Space A] [∀ i, T2Space (B i)] (a : Balls I A) (b : ∀ i, Balls Unit (B i))

def join : DependentStar.Data I a.outside (fun i => (b i).outside) Neck where
  left := a.neck
  right i := (b i).neck () ∘ flip
  open_left := a.open_neck
  open_right i := ((b i).open_neck ()).comp flip.isOpenEmbedding
  apart := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,e⟩
    exact disjoint_left.mp (a.apart h) (mem_range_self (polar z)) ⟨polar w,congrArg Subtype.val e⟩

theorem hausdorff : T2Space (join a b).Space := by
  apply (join a b).hausdorff
  intro i x y hy
  have far : y ∉ range ((b i).neck ()) := by
    rintro ⟨z,rfl⟩
    exact hy ⟨flip z,congrArg ((b i).neck ()) (flip_flip z)⟩
  obtain ⟨r,hr,hr',hx⟩ := a.clearance i x
  refine ⟨_,_,a.open_beyond i hr',(b i).open_beyond () (sub_lt_self 1 hr),
    hx,(b i).far () y far (1-r),?_⟩
  intro z hz h
  have u := (a.neck_beyond i z r).mp hz
  have v : 1-r < 1-z.2.val := ((b i).neck_beyond () (flip z) (1-r)).mp h
  linarith

theorem compact_cover :
    (join a b).mid '' a.trimmed ∪ (⋃ i, (join a b).side i '' (b i).trimmed) = univ := by
  apply eq_univ_of_forall
  rintro (x | ⟨i,y,hy⟩)
  · by_cases hx : x ∈ a.trimmed
    · exact .inl ⟨x,hx,rfl⟩
    obtain ⟨i,z,rfl,hz⟩ := a.small_of_not_trimmed x hx
    have hu : 1/2 ≤ (flip z).2.val := by change 1/2 ≤ 1-z.2.val; linarith
    exact .inr (mem_iUnion.mpr ⟨i,_,(b i).neck_trimmed () (flip z) hu,(join a b).seam i z⟩)
  · refine .inr (mem_iUnion.mpr ⟨i,y,?_,?_⟩)
    · by_contra h
      obtain ⟨_,z,rfl,_⟩ := (b i).small_of_not_trimmed y h
      exact hy ⟨flip z,congrArg ((b i).neck ()) (flip_flip z)⟩
    · rw [DependentStar.Data.side, dite_eq_right hy]

theorem compact [CompactSpace A] [∀ i, CompactSpace (B i)] : CompactSpace (join a b).Space := by
  apply isCompact_univ_iff.mp
  rw [← compact_cover a b]
  exact (a.compact_trimmed.image (join a b).mid_open.continuous).union
    (isCompact_iUnion fun i => (b i).compact_trimmed.image ((join a b).side_open i).continuous)

end S4Undecidability.SumGeometry

end
