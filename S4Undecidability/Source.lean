module

public import S4Undecidability.Promise

/-!
# Interface to a three-generator nine-relator source

Kegel, Li and Ren, arXiv:2609.10461v1, Theorem 1.1. Their presentation
record has a single field (a function from slots to signed words). We take
that field directly. The existence statement is an explicit hypothesis,
not imported from their challenge file.
-/

@[expose] public section

namespace S4Undecidability.Source

open WordMap Family Presentation

abbrev Slots := Fin 9 → Words (Fin 3)

def relations (p : Slots) := Set.range fun i => FreeGroup.mk (p i)

/-- Exact source requirement after projecting away the one-field record. -/
def ThreeNine : Prop := ∃ p : Slots, ¬ ComputablePred (wordProblem (relations p))

/-- Equal or redundant relators need not be counted twice. -/
theorem bound (p : Slots) : Nat.card (Fin 3) + Nat.card ↥(relations p) ≤ 21 := by
  let f := fun i => FreeGroup.mk (p i)
  have h := Nat.card_le_card_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective
  change Nat.card ↥(relations p) ≤ Nat.card (Fin 9) at h
  rw [Nat.card_fin] at h
  rw [Nat.card_fin]
  omega

theorem path_finite (W : Bool → FreeGroup Bool) (R : FreeGroup Bool) :
    (Path.pathRels W R).Finite := by
  let u (i : Bool) : FreeGroup PathSystem.Vertex := FreeGroup.of (.orig i)
  let c (i : Bool) : FreeGroup PathSystem.Vertex := FreeGroup.of (.copy i)
  let e : FreeGroup PathSystem.Vertex := FreeGroup.of .mid
  have fin := (Set.finite_range (fun i => bracket (u i) (c i))).union
    ((Set.finite_range (fun p : Bool × Bool => bracket (u p.1) (c p.2 * (u p.2)⁻¹))).union
    ((Set.finite_range (fun i => bracket (c i) (Path.incl (W i)))).union
    ((Set.finite_range (fun i => bracket e (c i))).union
    (Set.finite_singleton (bracket e (Path.incl R))))))
  apply fin.subset
  rintro _ (⟨i,rfl⟩ | ⟨i,j,_,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl)
  · exact .inl ⟨i,rfl⟩
  · exact .inr (.inl ⟨(i,j),rfl⟩)
  · exact .inr (.inr (.inl ⟨i,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨i,rfl⟩)))
  · exact .inr (.inr (.inr (.inr rfl)))

/-- A single fixed K with unsolvable word problem works on every negative
input. The presentation algorithm outputs signed words, not group elements.
The topological conversion from such presentations is not assumed here. -/
theorem algebraic_alternative (src : ThreeNine) (inf : Orders) :
    ∃ (p : Slots) (k : Set (FreeGroup PathSystem.Vertex))
      (out : Words (Fin 3) → Family.Code),
      ¬ ComputablePred (wordProblem (relations p)) ∧
      k.Finite ∧ ¬ ComputablePred (wordProblem k) ∧ Computable out ∧
      ∀ w, Family.Perfect (out w) ∧
        (Trivial (out w) ↔ wordProblem (relations p) w) ∧
        (¬ wordProblem (relations p) w →
          ∃ j : PresentedGroup k →* PresentedGroup (decode (out w)), Function.Injective j) := by
  obtain ⟨p,hp⟩ := src
  let _ : Finite ↥(relations p) := (Set.finite_range _).to_subtype
  let tab := Placement.ofCard (bound p)
  let n : Option (Fin 3) ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  obtain ⟨f,hf,he⟩ := algorithm tab n inf
  refine ⟨p, Reduction.pathRels tab n, f, hp, path_finite _ _, Reduction.path_unsolvable tab n hp,
    hf, fun w => ⟨?_, (he w).2.symm, ?_⟩⟩
  · rw [Family.Perfect, (he w).1]
    exact Six.perfect _ _
  · intro hw
    rw [(he w).1]
    exact ⟨_, embeds tab n inf (FreeGroup.mk w) hw⟩

/-- The resulting promise problem, using just the two named external inputs. -/
theorem no_recognizer (src : ThreeNine) (inf : Orders) : ¬ RecognizableOn Perfect Trivial := by
  obtain ⟨p,hp⟩ := src
  let _ : Finite ↥(relations p) := (Set.finite_range _).to_subtype
  exact perfect_promise (bound p) inf hp

end S4Undecidability.Source
