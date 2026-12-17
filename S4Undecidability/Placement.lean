module

public import S4Undecidability.Fresh
public import S4Undecidability.Support
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Placing the pairs (Peng, §6.1)

The two reserved positions contain the fresh letter. The slots starting at
44,46,…,84 accommodate any assignment of the generators and relators to
distinct slots. Unassigned positions contain the empty word. A partner is
defined even there, so a relator paired with the empty word is not lost.
-/

@[expose] public section

namespace S4Undecidability.Placement

open Support

/-- Swap adjacent positions without wrapping. The only unpaired position
is 178, outside the support allowed in §6. -/
def partner (i : Index) : Index :=
  if i.val = 178 then i else if i.val % 2 = 0 then i + 1 else i - 1

@[simp] theorem partner_zero : partner 0 = 1 := by decide
@[simp] theorem partner_one : partner 1 = 0 := by decide

theorem partner_involutive : Function.Involutive partner := by
  let _ : Fact (1 < 179) := ⟨by decide⟩
  intro i
  have hi := i.val_lt
  by_cases he : i.val = 178
  · simp [partner, he]
  by_cases h : i.val % 2 = 0
  · have ha : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add_of_lt, ZMod.val_one]
      rw [ZMod.val_one]; omega
    have ha' : (i + 1).val ≠ 178 := by omega
    have ha'' : (i + 1).val % 2 ≠ 0 := by omega
    simp only [partner, ite_eq_right he, ite_eq_left h, ite_eq_right ha', ite_eq_right ha'', add_sub_cancel_right]
  · have ha : (i - 1).val = i.val - 1 := by
      have ht : ((i.val - 1 : ℕ) : Index) = i - 1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← ht, ZMod.val_natCast_of_lt (by omega)]
    have ha' : (i - 1).val ≠ 178 := by omega
    have ha'' : (i - 1).val % 2 = 0 := by omega
    simp only [partner, ite_eq_right he, ite_eq_right h, ite_eq_right ha', ite_eq_left ha'', sub_add_cancel]

theorem partner_step {i : Index} (hi : used i) :
    partner i = i + 1 ∨ partner i = i - 1 := by
  rcases hi with rfl | rfl | hi
  · exact .inl (by simp)
  · exact .inr (by simp)
  have h : i.val ≠ 178 := by omega
  rw [partner, ite_eq_right h]
  split <;> simp

theorem partner_ne {i : Index} (hi : used i) : partner i ≠ i := by
  rcases partner_step hi with h | h <;> simp [h] <;> decide

variable {X : Type*} {rels : Set (FreeGroup X)}

/-- The facts needed from the chosen list, before any coding or action. -/
structure Table (rels : Set (FreeGroup X)) where
  word : Index → FreeGroup (Option X)
  zero : word 0 = FreeGroup.of none
  one : word 1 = FreeGroup.of none
  support : ∀ i, ¬ used i → word i = 1
  equal : ∀ i, Fresh.extend (PresentedGroup.mk rels) (word i) =
    Fresh.extend (PresentedGroup.mk rels) (word (partner i))
  diag : ∀ x : X, ∃ i : Index, (44 ≤ i.val ∧ i.val ≤ 84) ∧ partner i = i + 1 ∧
    word i = FreeGroup.of (some x) ∧ word (i + 1) = FreeGroup.of (some x)
  rel : ∀ r ∈ rels, ∃ i : Index, (44 ≤ i.val ∧ i.val ≤ 84) ∧ partner i = i + 1 ∧
    word i = FreeGroup.map some r ∧ word (i + 1) = 1

section Slots

variable {A : Type*} (e : A ↪ Fin 21)

/-- A slot is either reserved or determined by the given injection. -/
def first : Option A → ℕ
  | none => 0
  | some a => 44 + 2 * (e a).val

def pos (s : Option A × Bool) : Index :=
  ((first e s.1 + s.2.toNat : ℕ) : Index)

theorem pos_val (a : Option A) (b : Bool) :
    (pos e (a,b)).val = first e a + b.toNat := by
  apply ZMod.val_natCast_of_lt
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  cases a with
  | none => simp only [first]; omega
  | some i =>
    have hi := (e i).isLt
    simp only [first]; omega

theorem pos_injective : Function.Injective (pos e) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  have hv := congrArg ZMod.val h
  rw [pos_val, pos_val] at hv
  have he : b.toNat ≤ 1 := by cases b <;> decide
  have he' : b'.toNat ≤ 1 := by cases b' <;> decide
  have hs : a = a' := by
    cases a <;> cases a' <;> simp only [first] at hv
    · rfl
    · omega
    · omega
    · apply congrArg some
      apply e.injective
      apply Fin.ext
      omega
  subst a'
  have hb := Nat.add_left_cancel hv
  cases b <;> cases b' <;> simp_all

theorem pos_used (s : Option A × Bool) : used (pos e s) := by
  rcases s with ⟨_ | a,b⟩
  · cases b
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · right; right
    rw [pos_val, first]
    have ha := (e a).isLt
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    omega

theorem next_pos (a : Option A) :
    pos e (a,true) = pos e (a,false) + 1 := by
  simp [pos, Bool.toNat]

theorem partner_pos (a : Option A) (b : Bool) :
    partner (pos e (a,b)) = pos e (a,!b) := by
  have hf : partner (pos e (a,false)) = pos e (a,true) := by
    rw [next_pos, partner, pos_val]
    have h : first e a + false.toNat ≠ 178 ∧ (first e a + false.toNat) % 2 = 0 := by
      cases a with
      | none => simp [first]
      | some i =>
        have hi := (e i).isLt
        simp [first]; omega
    rw [ite_eq_right h.1, ite_eq_left h.2]
  cases b
  · exact hf
  · rw [← hf]; exact partner_involutive _

theorem start (a : A) :
    (44 ≤ (pos e (some a,false)).val ∧ (pos e (some a,false)).val ≤ 84) ∧
    partner (pos e (some a,false)) = pos e (some a,false) + 1 := by
  refine ⟨?_, (partner_pos e (some a) false).trans (next_pos e _)⟩
  rw [pos_val, first]
  have ha := (e a).isLt
  simp; omega

end Slots

def entry : Option (X ⊕ ↥rels) × Bool → FreeGroup (Option X)
  | (none, _) => FreeGroup.of none
  | (some (.inl x), _) => FreeGroup.of (some x)
  | (some (.inr r), false) => FreeGroup.map some r.val
  | (some (.inr _), true) => 1

theorem entry_equal (a : Option (X ⊕ ↥rels)) (b : Bool) :
    Fresh.extend (PresentedGroup.mk rels) (entry (a,b)) =
    Fresh.extend (PresentedGroup.mk rels) (entry (a,!b)) := by
  rcases a with _ | (x | r)
  · rfl
  · rfl
  · have h := PresentedGroup.one_of_mem r.property
    cases b <;> simp [entry, h]

/-- Explicit placement for any given assignment of pairs to slots. -/
noncomputable def ofEmbedding (e : (X ⊕ ↥rels) ↪ Fin 21) : Table rels := by
  let v := Function.extend (pos e) entry (fun _ => 1)
  have read (a) (b) : v (pos e (a,b)) = entry (a,b) :=
    (pos_injective e).extend_apply entry (fun _ => 1) (a,b)
  have blank (i) (h : ¬ ∃ s, pos e s = i) : v i = 1 :=
    Function.extend_apply' _ _ _ h
  refine ⟨v, read none false, read none true, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply blank
    rintro ⟨s,rfl⟩
    exact hi (pos_used e s)
  · intro i
    by_cases h : ∃ s, pos e s = i
    · obtain ⟨⟨a,b⟩,rfl⟩ := h
      rw [partner_pos, read, read]
      exact entry_equal a b
    · have h' : ¬ ∃ s, pos e s = partner i := by
        rintro ⟨⟨a,b⟩,he⟩
        exact h ⟨(a,!b), by rw [← partner_pos, he, partner_involutive i]⟩
      rw [blank i h, blank _ h']
  · intro x
    have hs := start e (.inl x)
    refine ⟨_, hs.1, hs.2, read _ _, ?_⟩
    rw [← next_pos]; exact read _ _
  · intro r hr
    have hs := start e (.inr ⟨r,hr⟩)
    refine ⟨_, hs.1, hs.2, read _ _, ?_⟩
    rw [← next_pos]; exact read _ _

/-- The second size bound of §6.1 suffices for the placement. -/
noncomputable def ofCard [Finite X] [Finite ↥rels] (h : Nat.card X + Nat.card ↥rels ≤ 21) :
    Table rels := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite ↥rels
  have he : Nonempty ((X ⊕ ↥rels) ↪ Fin 21) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_sum]
    exact h
  exact ofEmbedding (Classical.choice he)

end S4Undecidability.Placement
