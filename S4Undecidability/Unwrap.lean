module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Order.Group.Int

/-!
# Increasing lifts of cyclic order permutations

Cut the cyclic order at its least element, then concatenate integer-indexed
copies of that interval. No topology or completeness of the order is needed.
Lifting is normalized by requiring the cut point to stay in sheet zero.
-/

@[expose] public section

namespace S4Undecidability.Unwrap

open Equiv

abbrev X (P : Type*) := ℤ ×ₗ P

def deck (P : Type*) : Perm (X P) where
  toFun x := toLex ((ofLex x).1 + 1, (ofLex x).2)
  invFun x := toLex ((ofLex x).1 - 1, (ofLex x).2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

variable {P : Type*}

def proj (x : X P) : P := (ofLex x).2

theorem proj_surjective (P : Type*) : Function.Surjective (proj (P := P)) :=
  fun p => ⟨toLex (0,p), rfl⟩

theorem deck_zpow (n : ℤ) (x : X P) :
    (deck P ^ n) x = toLex ((ofLex x).1 + n, proj x) := by
  induction n using Int.induction_on with
  | zero => simp [proj]
  | succ n ih =>
    rw [zpow_add, zpow_one, (Commute.self_zpow (deck P) n).symm.eq, Perm.mul_apply, ih]
    simp [deck, add_assoc]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, (Commute.self_zpow (deck P) _).inv_left.symm.eq,
      Perm.mul_apply, ih]
    simp [deck, sub_eq_add_neg, add_assoc]

@[simp] theorem proj_deck_zpow (n : ℤ) (x : X P) : proj ((deck P ^ n) x) = proj x := by
  rw [deck_zpow]; rfl

theorem deck_increasing (P : Type*) [LinearOrder P] : StrictMono (deck P) := by
  intro x y h
  simpa [deck, Prod.Lex.lt_iff] using h

theorem deck_moves (P : Type*) [LinearOrder P] [OrderBot P] : ∃ x, x < deck P x :=
  ⟨toLex (0,⊥), Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : (0 : ℤ) < 0 + 1))⟩

variable [LinearOrder P] [OrderBot P]

/-- The positive triples that start at the cut are sent to positive triples. -/
def good (p : Perm P) : Prop :=
  ∀ x y : P, ⊥ < x → x < y →
    ((p ⊥ < p x ∧ p x < p y) ∨ (p x < p y ∧ p y < p ⊥) ∨ (p y < p ⊥ ∧ p ⊥ < p x))

def bump (p : Perm P) (x : P) : ℤ := if p x < p ⊥ then 1 else 0

/-- Crossing the cut adds one sheet. The inverse uses the original point's bump. -/
def lift (p : Perm P) : Perm (X P) where
  toFun x := toLex ((ofLex x).1 + bump p (proj x), p (proj x))
  invFun y := toLex ((ofLex y).1 - bump p (p.symm (proj y)), p.symm (proj y))
  left_inv := by intro x; simp [proj]
  right_inv := by intro x; simp [proj]

private theorem within (p : Perm P) (hp : good p) {x y : P} (h : x < y) :
    bump p x < bump p y ∨ bump p x = bump p y ∧ p x < p y := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with hx | hx
  · subst x
    rcases lt_or_gt_of_ne (p.injective.ne h.ne) with ha | ha
    · simp [bump, ha.not_gt, ha]
    · simp [bump, ha]
  rcases hp x y hx h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · simp [bump, a.not_gt, (a.trans b).not_gt, b]
  · simp [bump, b, (a.trans b), a]
  · simp [bump, a, b.not_gt]

theorem lift_increasing (p : Perm P) (hp : good p) : StrictMono (lift p) := by
  intro x y h
  change toLex ((ofLex x).1 + bump p (proj x), p (proj x)) <
    toLex ((ofLex y).1 + bump p (proj y), p (proj y))
  rw [Prod.Lex.toLex_lt_toLex]
  dsimp only
  rcases Prod.Lex.lt_iff.mp h with h | ⟨he,h⟩
  · -- Only the last segment of a sheet can land in the next sheet.
    unfold bump
    split <;> split
    · left; omega
    · rename_i hx hy
      exact or_iff_not_imp_left.mpr fun hn => ⟨by omega, hx.trans_le (not_lt.mp hy)⟩
    · left; omega
    · left; omega
  · rw [he, add_lt_add_iff_left, add_right_inj]
    exact within p hp h

theorem lift_commute (p : Perm P) : Commute (lift p) (deck P) := by
  apply Equiv.ext
  intro x
  simp [lift, deck, proj, add_right_comm]

theorem lift_exists (p : Perm P) (hp : good p) :
    ∃ f : Perm (X P), StrictMono f ∧ Commute f (deck P) ∧ ∀ x, proj (f x) = p (proj x) :=
  ⟨lift p, lift_increasing p hp, lift_commute p, fun _ => rfl⟩

/-- The image of a single sheet is trapped between two consecutive
images of the cut. Preserving projection prevents wrapping within that strip. -/
theorem eq_deck_zpow (f : Perm (X P)) (hf : StrictMono f) (hc : Commute f (deck P))
    (hp : ∀ x, proj (f x) = proj x) : ∃ n : ℤ, f = deck P ^ n := by
  let o : X P := toLex (0,⊥)
  let n := (ofLex (f o)).1
  have ho : f o = toLex (n,⊥) := by
    apply ofLex.injective
    exact Prod.ext rfl (hp o)
  have first (p : P) : f (toLex (0,p)) = toLex (n,p) := by
    have lo : o ≤ toLex (0,p) := Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,bot_le⟩)
    have hi : toLex (0,p) < deck P o :=
      Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : (0 : ℤ) < 0+1))
    have lower := Prod.Lex.monotone_fst _ _ (hf.monotone lo)
    have upper := hf hi
    rw [← Perm.mul_apply, hc.eq, Perm.mul_apply, ho, Prod.Lex.lt_iff] at upper
    have hu : (ofLex (f (toLex (0,p)))).1 < n + 1 :=
      upper.resolve_right (fun b => (not_lt_of_ge bot_le) b.2)
    change n ≤ _ at lower
    apply ofLex.injective
    exact Prod.ext (show (ofLex (f (toLex (0,p)))).1 = n by omega) (hp _)
  refine ⟨n, Equiv.ext fun x => ?_⟩
  have shift : (deck P ^ (ofLex x).1) (toLex (0,proj x)) = x := by
    rw [deck_zpow]
    simp [proj]
  calc
    f x = f ((deck P ^ (ofLex x).1) (toLex (0,proj x))) := congrArg f shift.symm
    _ = (deck P ^ (ofLex x).1) (f (toLex (0,proj x))) := by
      rw [← Perm.mul_apply, (hc.zpow_right _).eq, Perm.mul_apply]
    _ = (deck P ^ n) x := by rw [first, deck_zpow, deck_zpow]; simp [proj, add_comm]

end S4Undecidability.Unwrap
