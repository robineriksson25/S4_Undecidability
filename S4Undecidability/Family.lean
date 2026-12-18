module

public import S4Undecidability.Tower

/-!
# Algebraic alternative on the six-factor family

This file isolates the two inputs still needed for undecidability of this
group family: a small unsolvable presentation and infinite order in the
six filling groups. The latter follows from the geometric lift data of §3.
Nothing here assumes a homeomorphism recognizer on malformed inputs.
-/

@[expose] public section

namespace S4Undecidability.Family

open Tower WordMap Presentation

/-- The required order input can be discharged before varying the word. -/
def Orders : Prop := ∀ i : Six.Idx, ¬ IsOfFinOrder (root i)

theorem orders_of_lifts {Y : Type*} [LinearOrder Y]
    (lifts : ∀ i, Lift.Lifts Y (Six.q i)) : Orders := by
  intro i
  exact ((lifts i).vertex (Six.primes i).1 (Six.primes i).2).1

variable {X : Type} {d : Set (FreeGroup X)} (tab : Placement.Table d) (num : Option X ↪ ℕ)

abbrev R := Three.R (Orbit.W tab num)
abbrev GroupAt (w : FreeGroup X) := Six.G (R tab num) (Reduction.V num w)

/-- The same path group embeds for every negative input. -/
theorem embeds (inf : Orders) (w : FreeGroup X) (hw : PresentedGroup.mk d w ≠ 1) :
    Function.Injective (Six.fromPath (R tab num) (Reduction.V num w)) :=
  embedding inf _ ((Reduction.path_cases tab num w).2 hw)

/-- Exact triviality criterion for the explicitly presented group. -/
theorem trivial_iff (inf : Orders) (w : FreeGroup X) :
    Subsingleton (GroupAt tab num w) ↔ PresentedGroup.mk d w = 1 := by
  constructor
  · intro h
    by_contra hn
    have v := (Reduction.path_cases tab num w).1.mpr
    exact hn (v (embeds tab num inf w hn (h.elim _ _)))
  · intro hw
    have h := Six.collapse tab num w hw
    exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- Group triviality on finite lists of relators, with 24 available generators. -/
def Trivial (l : List (Words Six.Alphabet)) : Prop := Subsingleton (PresentedGroup (decode l))

variable [Primcodable X] [Finite X]

/-- Produce a computable list of relators and prove correctness on every
raw input. The table and the numbering are fixed independently of the input. -/
theorem algorithm (inf : Orders) :
    ∃ f : Words X → List (Words Six.Alphabet), Computable f ∧
      ∀ w, decode (f w) = Six.rels (R tab num) (Reduction.V num (FreeGroup.mk w)) ∧
        (wordProblem d w ↔ Trivial (f w)) := by
  obtain ⟨f,hf,he⟩ := computable_family (R tab num) num
  refine ⟨f,hf,fun w => ⟨he w,?_⟩⟩
  rw [Trivial, he]
  exact (trivial_iff tab num inf _).symm

/-- Neither an embedding witness nor a solution to the source word
problem is part of the output algorithm. -/
theorem reduction [Finite ↥d] (bound : Nat.card X + Nat.card ↥d ≤ 21) (inf : Orders) :
    wordProblem d ≤₀ Trivial := by
  let n : Option X ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  obtain ⟨f,hf,h⟩ := algorithm (Placement.ofCard bound) n inf
  exact ⟨f,hf,fun w => (h w).2⟩

theorem undecidable [Finite ↥d] (bound : Nat.card X + Nat.card ↥d ≤ 21) (inf : Orders)
    (hu : ¬ ComputablePred (wordProblem d)) : ¬ ComputablePred Trivial :=
  fun ht => hu (ComputablePred.computable_of_manyOneReducible (reduction bound inf) ht)

end S4Undecidability.Family
