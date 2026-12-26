module

public import S4Undecidability.Plane
import Mathlib.Tactic.Linarith

/-!
# Geometric boundary loops of the twice-punctured plane

Moving a crossing point within the same overlap strip does not change
the van Kampen leg. This lets us choose the two endpoints of each pair of
semicircles independently, so all three circles can be disjoint.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Cuffs

open OAI.AlgebraicTopology.VanKampen Seams Pants
open Path.Homotopic.Quotient (trans_assoc)

private theorem share {M : Type} [TopologicalSpace M] {x y z w : M}
    (p : Arrow x z) (q : Arrow y z) (r : Arrow z w) :
    p ▷ q.symm = (p ▷ r) ▷ (q ▷ r).symm := by
  simp [trans_assoc]

private theorem around {M : Type} [TopologicalSpace M] {x y z w : M}
    (p : Arrow x z) (q : Arrow y z) (u v : Arrow z w) :
    (p ▷ q.symm) ▷ ((p ▷ u) ▷ (q ▷ v).symm).symm =
      p ▷ v ▷ u.symm ▷ p.symm := by
  simp [trans_assoc]

section Moving

variable {M : Type} [TopologicalSpace M] (P : StarCover Unit Seam M)
  (hu : SimplyConnectedSpace P.U) (hv : SimplyConnectedSpace (P.V ()))

include hu hv

/-- The crossing may be placed anywhere in the designated strip. -/
theorem change_crossing (i : Seam) (x : P.E () i)
    (u : Arrow P.center (P.leftInclusion () i x))
    (v : Arrow (P.sideBasepoint ()) (P.rightInclusion () i x)) :
    P.connectingPath () i = u.map (into P.U) ▷ (v.map (into (P.V ()))).symm := by
  let r : Arrow (P.overlapBasepoint () i) x := ⟦PathConnectedSpace.somePath _ _⟧
  have a : u = P.leftPath () i ▷ r.map (P.leftInclusion () i) := Subsingleton.elim _ _
  have b : v = P.rightPath () i ▷ r.map (P.rightInclusion () i) := Subsingleton.elim _ _
  rw [a,b]
  erw [map_trans (into P.U) (P.leftPath () i) (r.map (P.leftInclusion () i)),
    map_trans (into (P.V ())) (P.rightPath () i) (r.map (P.rightInclusion () i)),
    P.bridge_map r]
  exact share _ _ _

/-- Go from x to y in the lower patch, and return in the upper patch.
Transport to the common basepoint through the upper patch. -/
theorem read_arcs (i : Port) (x : P.E () (ends i).1) (y : P.E () (ends i).2)
    (stem : Arrow P.center (P.leftInclusion () _ x))
    (lower : Arrow (P.rightInclusion () _ x) (P.rightInclusion () _ y))
    (upper : Arrow (P.leftInclusion () _ x) (P.leftInclusion () _ y)) :
    toPathClass (cuff P i) =
      stem.map (into P.U) ▷ lower.map (into (P.V ())) ▷
      (upper.map (into P.U)).symm ▷ (stem.map (into P.U)).symm := by
  let v : Arrow (P.sideBasepoint ()) (P.rightInclusion () _ x) :=
    ⟦PathConnectedSpace.somePath _ _⟧
  rw [cuff_path, change_crossing P hu hv _ x stem v,
    change_crossing P hu hv _ y (stem ▷ upper) (v ▷ lower)]
  rw [map_trans, map_trans]
  exact around _ _ _ _

end Moving

open Plane Real

/-- Two small counterclockwise circles about the punctures and a large
clockwise circle about the origin. The latter goes around the end at infinity. -/
def center : Port → ℝ
  | .first => -1
  | .second => 1
  | .third => 0

def radius : Port → ℝ
  | .first | .second => 1/2
  | .third => 3

def dx : Port → ℝ
  | .first | .second => -1/2
  | .third => 3

def startX (i : Port) := center i + dx i
def endX (i : Port) := center i - dx i

theorem start_mem (i : Port) : startX i ∈ region (ends i).1 := by
  cases i <;> norm_num [ends, region, startX, center, dx]

theorem end_mem (i : Port) : endX i ∈ region (ends i).2 := by
  cases i <;> norm_num [ends, region, endX, center, dx]

def point (j : Seam) (x : ℝ) (hx : x ∈ region j) : cover.E () j :=
  ⟨⟨(x,0), Or.inl ((regions x).mp ⟨j,hx⟩)⟩, hx, Set.mem_univ _⟩

def start (i : Port) := point _ _ (start_mem i)
def stop (i : Port) := point _ _ (end_mem i)

def arc (i : Port) (s : ℝ) (t : unitInterval) : E :=
  (center i + dx i * cos (π * t.val), s * radius i * sin (π * t.val))

@[simp] theorem arc_zero (i : Port) (s : ℝ) : arc i s 0 = (startX i,0) := by
  simp [arc, startX]

@[simp] theorem arc_one (i : Port) (s : ℝ) : arc i s 1 = (endX i,0) := by
  simp [arc, endX, sub_eq_add_neg]

theorem arc_mem (i : Port) (s : ℝ) (hs : s ≠ 0) (t : unitInterval) :
    arc i s t ∈ patch s := by
  by_cases h₀ : t = 0
  · rw [h₀, arc_zero]; exact .inl ((regions _).mp ⟨_,start_mem i⟩)
  by_cases h₁ : t = 1
  · rw [h₁, arc_one]; exact .inl ((regions _).mp ⟨_,end_mem i⟩)
  have l : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => h₀ (Subtype.ext h.symm))
  have r : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => h₁ (Subtype.ext h))
  have pos := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos l)
    (mul_lt_of_lt_one_right pi_pos r)
  have rad : 0 < radius i := by cases i <;> norm_num [radius]
  right
  change 0 < s * (s * radius i * sin (π * t.val))
  rw [← mul_assoc, ← mul_assoc]
  exact mul_pos (mul_pos (mul_self_pos.mpr hs) rad) pos

def path (i : Port) (s : ℝ) (hs : s ≠ 0) :
    Path (⟨(start i).val, Or.inl ((regions _).mp ⟨_,start_mem i⟩)⟩ : restrict (patch s))
      ⟨(stop i).val, Or.inl ((regions _).mp ⟨_,end_mem i⟩)⟩ where
  toFun t := ⟨⟨arc i s t, patch_sub s (arc_mem i s hs t)⟩, arc_mem i s hs t⟩
  source' := Subtype.ext (Subtype.ext (arc_zero i s))
  target' := Subtype.ext (Subtype.ext (arc_one i s))
  continuous_toFun := by unfold arc; fun_prop

def stem (i : Port) : Arrow cover.center (cover.leftInclusion () _ (start i)) :=
  ⟦PathConnectedSpace.somePath _ _⟧

def upper (i : Port) : Arrow (cover.leftInclusion () _ (start i))
    (cover.leftInclusion () _ (stop i)) := ⟦path i 1 one_ne_zero⟧

def lower (i : Port) : Arrow (cover.rightInclusion () _ (start i))
    (cover.rightInclusion () _ (stop i)) := ⟦path i (-1) (by norm_num)⟧

def based (i : Port) : Loops Surface cover.basepoint :=
  toLoop ((stem i).map (into cover.U) ▷ (lower i).map (into (cover.V ())) ▷
    ((upper i).map (into cover.U)).symm ▷ ((stem i).map (into cover.U)).symm)

theorem based_eq (i : Port) : based i = cuff cover i := by
  apply toPathClass_injective
  exact (read_arcs cover (patch_sc 1 one_ne_zero) (patch_sc (-1) (by norm_num))
    i (start i) (stop i) (stem i) (lower i) (upper i)).symm

theorem marked_circles : ∃ e : Loops Surface cover.basepoint ≃* FreeGroup Bool,
    ∀ i, e (based i) = (images (Attaching.boundaryLetter i)).1 := by
  obtain ⟨e,h⟩ := Plane.marked
  exact ⟨e,fun i => by rw [based_eq,h]⟩

/-- Squared Euclidean distance (the product type itself has a sup metric). -/
def distSq (i : Port) (p : E) := (p.1 - center i)^2 + p.2^2

theorem arc_circle (i : Port) (s : ℝ) (hs : s = 1 ∨ s = -1) (t : unitInterval) :
    distSq i (arc i s t) = radius i ^ 2 := by
  have h : dx i ^ 2 = radius i ^ 2 := by cases i <;> norm_num [dx,radius]
  simp only [distSq, arc, add_sub_cancel_left, mul_pow, h]
  have he : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [he, one_mul, ← mul_add, cos_sq_add_sin_sq, mul_one]

def annulus (i : Port) : Set E :=
  {p | 0 < distSq i p ∧ match i with
    | .first | .second => distSq i p < (3/4 : ℝ)^2
    | .third => 2^2 < distSq i p}

theorem open_annulus (i : Port) : IsOpen (annulus i) := by
  have cont : Continuous (distSq i) := by unfold distSq; fun_prop
  cases i
  · exact (isOpen_lt continuous_const cont).inter (isOpen_lt cont continuous_const)
  · exact (isOpen_lt continuous_const cont).inter (isOpen_lt cont continuous_const)
  · exact (isOpen_lt continuous_const cont).inter (isOpen_lt continuous_const cont)

theorem arc_mem_annulus (i : Port) (s : ℝ) (hs : s = 1 ∨ s = -1) (t : unitInterval) :
    arc i s t ∈ annulus i := by
  cases i <;> simp only [annulus, Set.mem_ofPred_eq, arc_circle _ _ hs] <;> norm_num [radius]

theorem annulus_sub (i : Port) : annulus i ⊆ domain := by
  rw [domain_eq]
  intro p hp
  rintro (h | h)
  · change p = (-1,0) at h
    subst p; cases i <;> norm_num [annulus, distSq, center] at hp
  · change p = (1,0) at h
    subst p; cases i <;> norm_num [annulus, distSq, center] at hp

theorem annuli_disjoint : Pairwise (fun i j => Disjoint (annulus i) (annulus j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ⟨x,y⟩ hi hj
  have h₀ := sq_nonneg x
  have h₁ := sq_nonneg y
  have h₂ := sq_nonneg (x+2)
  have h₃ := sq_nonneg (x-2)
  cases i <;> cases j <;> first | contradiction |
    simp only [annulus, Set.mem_ofPred_eq, distSq, center] at hi hj; nlinarith

end S4Undecidability.Cuffs

end
