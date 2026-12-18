module

public import S4Undecidability.Six
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum

/-!
# Output a finite presentation of the six-factor group (Peng, §§4 and 8)

A presentation on a fixed alphabet is encoded by a finite list of signed
words. We do not need a computable enumeration of a varying quotient or
its relations: all tags are fixed and only the four commutations at the
zeroth factor depend on the input.
-/

@[expose] public section

namespace S4Undecidability.Presentation

open WordMap Six PathSystem
open Lift (Letter)

/-- Encode the four letters of a single filling using two bits. -/
def letterEquiv : Letter ≃ Bool × Bool where
  toFun
    | .k => (false,false)
    | .l => (false,true)
    | .h => (true,false)
    | .f => (true,true)
  invFun
    | (false,false) => .k
    | (false,true) => .l
    | (true,false) => .h
    | (true,true) => .f
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,j⟩; cases i <;> cases j <;> rfl

instance : Primcodable Letter := Primcodable.ofEquiv _ letterEquiv
instance : Finite Letter := Finite.of_equiv _ letterEquiv.symm
instance : Finite Vertex := Finite.of_equiv _ Reduction.vertexEquiv

/-- A fixed presentation can use any representatives and order; in particular
repeated words in the list do not add new relators. -/
def decode (l : List (Words Alphabet)) : Set (FreeGroup Alphabet) :=
  FreeGroup.mk '' {w | w ∈ l}

private abbrev Tag := (Σ i : Idx, ↥(factorRels i)) ⊕ Alphabet

private theorem tagFinite : Finite Tag := by
  have hf (i : Idx) : (factorRels i).Finite := by simp [factorRels, Lift.relators]
  let _ : ∀ i, Finite ↥(factorRels i) := fun i => (hf i).to_subtype
  infer_instance

variable (R : FreeGroup Bool)

private def relation : Tag → FreeGroup Vertex → FreeGroup Alphabet
  | .inl ⟨i,r⟩ => fun _ => FreeGroup.map (Prod.mk i) r.val
  | .inr (i,x) => fun V => bracket (B R V i) (FreeGroup.of (i,x))

private theorem range_eq (V : FreeGroup Vertex) :
    Set.range (fun j => relation R j V) = rels R V := by
  ext w
  constructor
  · rintro ⟨(⟨i,r⟩ | ⟨i,x⟩),rfl⟩
    · exact .inl ⟨i,r,r.property,rfl⟩
    · exact .inr ⟨i,x,rfl⟩
  · rintro (⟨i,r,hr,rfl⟩ | ⟨i,x,rfl⟩)
    · exact ⟨.inl ⟨i,⟨r,hr⟩⟩,rfl⟩
    · exact ⟨.inr (i,x),rfl⟩

theorem rels_finite (V : FreeGroup Vertex) : (rels R V).Finite := by
  let _ := tagFinite
  rw [← range_eq]
  exact Set.finite_range _

private theorem relation_realizable_aux
    (h : Realizable (fun V : FreeGroup Vertex => B R V none))
    (j : Tag) : Realizable (relation R j) := by
  rcases j with ⟨i,r⟩ | ⟨(_ | i),x⟩
  · simp only [relation]; exact Realizable.const _
  · simp only [relation]
    exact h.bracket (Realizable.const _)
  · simp only [relation, B]; exact Realizable.const _

private theorem zeroth_realizable (P A : FreeGroup Alphabet) :
    Realizable (fun V => FreeGroup.lift H V * P * A) :=
  ((Realizable.hom (FreeGroup.lift H)).mul (Realizable.const P)).mul (Realizable.const A)

private theorem relation_realizable (j : Tag) : Realizable (relation R j) :=
  relation_realizable_aux R (zeroth_realizable (product R) T⁻¹) j

/-- A finite list of individually computable outputs is computable even
when the fixed indexing type carries no computability instance. -/
private theorem collect {I A D : Type} [Primcodable A] [Primcodable D]
    (g : I → A → D) (hg : ∀ i, Computable (g i)) (l : List I) :
    Computable (fun w => l.map fun i => g i w) := by
  induction l with
  | nil => exact Computable.const []
  | cons a l ih => exact Computable.list_cons.comp (hg a) ih

/-- Compute the relator list for G(V) from any signed representative of V. -/
theorem computable_rels :
    ∃ f : Words Vertex → List (Words Alphabet), Computable f ∧
      ∀ w, decode (f w) = rels R (FreeGroup.mk w) := by
  classical
  let _ := tagFinite
  let _ := Fintype.ofFinite Tag
  let l := (Finset.univ : Finset Tag).toList
  choose g cg hg using fun j => relation_realizable R j
  refine ⟨_, collect g cg l, fun w => ?_⟩
  rw [← range_eq]
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨j,(hg j w).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨g j w, List.mem_map.mpr ⟨j,by simp [l],rfl⟩, hg j w⟩

/-- The group-presentation part of the algorithm in §8, now starting on
raw words of the source alphabet. This does not yet produce a triangulation. -/
theorem computable_family {X : Type} [Primcodable X] [Finite X] (num : Option X ↪ ℕ) :
    ∃ f : Words X → List (Words Alphabet), Computable f ∧
      ∀ w, decode (f w) = rels R (Reduction.V num (FreeGroup.mk w)) := by
  obtain ⟨g,cg,hg⟩ := Reduction.V_realizable num
  obtain ⟨f,cf,hf⟩ := computable_rels R
  exact ⟨f ∘ g, cf.comp cg, fun w => by rw [Function.comp_apply, hf, hg]⟩

end S4Undecidability.Presentation
