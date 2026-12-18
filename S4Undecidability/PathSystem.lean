module

public import S4Undecidability.Graph
public import S4Undecidability.Reduction

/-!
# The five-vertex path in the surgery group (Peng §§4, 5, 8)

The order b,s,c,d,e is not the adjacency order b,c,e,d,s. Keeping them
separate ensures that every oriented edge occurs just once in P.
-/

@[expose] public section

namespace S4Undecidability.PathSystem

open Path.Vertex Subgroup
open FreeGroup (of)

abbrev Vertex := Path.Vertex Bool

def vertices : List Vertex := [orig false, orig true, copy false, copy true, mid]

def later : Vertex → List Vertex
  | orig i => [copy i]
  | copy _ => [mid]
  | mid => []

def rank : Vertex → ℕ
  | orig false => 0
  | orig true => 1
  | copy false => 2
  | copy true => 3
  | mid => 4

theorem rank_inj : Function.Injective rank := by
  let back : ℕ → Vertex
    | 0 => orig false
    | 1 => orig true
    | 2 => copy false
    | 3 => copy true
    | _ => mid
  have h : Function.LeftInverse back rank := by
    rintro (i | i | _)
    · cases i <;> rfl
    · cases i <;> rfl
    · rfl
  exact h.injective

local instance : LinearOrder Vertex := LinearOrder.lift' rank rank_inj
local instance : Fintype Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv

/-- The labels under the vertices of Figure 1. -/
def label (R : FreeGroup Bool) : Vertex → FreeGroup Vertex
  | orig i => of (copy (!i)) * (of (orig (!i)))⁻¹
  | copy i => Path.incl (Path.pathWords 160205 i)
  | mid => Path.incl R

variable {G : Type*} [Group G] (D : Graph.System Vertex G) (R : FreeGroup Bool)

def P : G := D.product later (fun i => FreeGroup.lift D.h (label R i)) vertices

/-- The six surgery conditions, in terms of the images of the factors.
The five positive-index relations are fields of D. -/
structure Realizes (V : FreeGroup Vertex) where
  H₀ : Subgroup G
  k₀ : G
  k_mem : k₀ ∈ H₀
  t_mem : D.t ∈ H₀
  differences : H₀ ≤ closure (Set.range fun a : ℤ =>
    (D.t ^ a)⁻¹ * k₀ * (D.t ^ a) * k₀⁻¹)
  generate : H₀ ⊔ (⨆ i, D.H i) = ⊤
  surgery : FreeGroup.lift D.h V * P D R * D.t⁻¹ ∈ centralizer H₀

namespace Realizes

variable {D R} {V : FreeGroup Vertex} (M : Realizes D R V)
include M

theorem separate :
    P D R = 1 ∧ ∀ i, FreeGroup.lift D.h (label R i) ∈ centralizer (D.H i) ∧
      ∀ j ∈ later i, D.H j ≤ centralizer (D.H i) := by
  have mem (w : FreeGroup Vertex) : FreeGroup.lift D.h w ∈ closure (Set.range D.h) := by
    rw [← FreeGroup.range_lift_eq_closure]
    exact ⟨w, rfl⟩
  refine D.separate (later := later) (R := fun i => FreeGroup.lift D.h (label R i))
    ?_ ?_ (fun i => mem _) (mem V) vertices ?_ ?_ (M.surgery _ M.t_mem)
  · rintro (i | i | _) j hj <;> simp [later] at hj
    · subst j; cases i <;> decide
    · subst j; cases i <;> decide
  · intro i; cases i <;> simp [later]
  · decide
  · rintro (i | i | _)
    · cases i <;> simp [vertices]
    · cases i <;> simp [vertices]
    · simp [vertices]

/-- The nine relators of (5.2) are consequences, not additional assumptions. -/
theorem valid : ∀ r ∈ Path.pathRels (Path.pathWords 160205) R, FreeGroup.lift D.h r = 1 := by
  have edge (i j) (hij : j ∈ later i) : Commute (D.h i) (D.h j) :=
    (M.separate.2 i).2 j hij (D.h_mem j) _ (D.h_mem i)
  have lab (i) : Commute (D.h i) (FreeGroup.lift D.h (label R i)) :=
    (M.separate.2 i).1 _ (D.h_mem i)
  rintro r (⟨i,rfl⟩ | ⟨i,j,hij,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl) <;>
    simp only [map_bracket, bracket_eq_one, FreeGroup.lift_apply_of]
  · exact edge (orig i) (copy i) (by simp [later])
  · have h : j = !i := by cases i <;> cases j <;> simp_all only [ne_eq, not_true_eq_false, Bool.not_true, Bool.not_false]
    subst j
    exact lab (orig i)
  · exact lab (copy i)
  · exact (edge (copy i) mid (by simp [later])).symm
  · exact lab mid

def η (M : Realizes D R V) : Path.K (Path.pathWords 160205) R →* G := PresentedGroup.toGroup M.valid

theorem transport (w : FreeGroup Vertex) :
    M.η (PresentedGroup.mk (Path.pathRels (Path.pathWords 160205) R) w) =
    FreeGroup.lift D.h w := rfl

/-- Theorem 4.1(i), specialized to the path, starting with equality in K. -/
theorem collapse (hv : PresentedGroup.mk (Path.pathRels (Path.pathWords 160205) R) V = 1) :
    ∀ x : G, x = 1 := by
  apply D.collapse M.k_mem M.t_mem M.differences M.generate M.surgery _ M.separate.1
  rw [← M.transport, hv, map_one]

end Realizes

/-- The yes branch of §8, starting with a word in the source presentation. -/
theorem collapse_of_word {X : Type} {rels : Set (FreeGroup X)} (t : Placement.Table rels)
    (num : Option X ↪ ℕ) (w : FreeGroup X)
    (M : Realizes D (Three.R (Orbit.W t num)) (Reduction.V num w))
    (hw : PresentedGroup.mk rels w = 1) : ∀ x : G, x = 1 :=
  M.collapse ((Reduction.path_cases t num w).1.mp hw)

end S4Undecidability.PathSystem
