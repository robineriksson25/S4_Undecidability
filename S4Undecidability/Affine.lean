module

public import S4Undecidability.Basic
public import S4Undecidability.Slices
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# Peng, §§7.1–7.2: the affine action and the single relator

Before proving the commutations we work on free words, so evaluating `W`
does not assume that letters in different residue classes commute.
-/

@[expose] public section

namespace S4Undecidability.Affine

open Slices

variable {G : Type*} [Group G]

/-- Right conjugation, as in the paper. -/
def act (g : G) : MulAut G := (MulAut.conj g).symm

theorem act_mul (g h x : G) : act (g * h) x = act h (act g x) := by
  simp only [act, MulAut.conj_symm_apply, mul_inv_rev, mul_assoc]

def T (b s : G) : G := bracket b s

def A (b s : G) : G := b * (T b s)⁻¹

/-- The two relations of the group before imposing (7.3). -/
structure Relations (b s : G) : Prop where
  fixed : Commute s (A b s)
  periodic : Commute b (T b s ^ 160205)

variable (b s : G)

theorem split_b : A b s * T b s = b := inv_mul_cancel_right _ _

theorem act_b : act s b = b * T b s := by
  simp only [act, MulAut.conj_symm_apply, T, bracket]
  group

theorem act_T (h : Relations b s) : act s (T b s) = T b s ^ 2 := by
  have hf : act s (A b s) = A b s := h.fixed.inv_mul_cancel
  apply mul_left_cancel (a := A b s)
  calc
    _ = act s (A b s * T b s) := by rw [map_mul, hf]
    _ = A b s * T b s ^ 2 := by rw [split_b, act_b, pow_two, ← mul_assoc, split_b]

theorem period_A (h : Relations b s) : Commute (T b s ^ 160205) (A b s) :=
  h.periodic.symm.mul_right ((Commute.refl _).pow_left _).inv_right

/-- Inverse CRT, selecting the literal exponent in `[0,160205)`. -/
def index (u : Primary) (i : Slice) : ℕ :=
  ((ZMod.chineseRemainder (by decide : Nat.Coprime (179 ^ 2) 5)).symm (u, i)).val

theorem index_lt (u : Primary) (i : Slice) : index u i < 160205 := ZMod.val_lt _

theorem index_cast (u : Primary) (i : Slice) :
    (index u i : Primary) = u ∧ (index u i : Slice) = i := by
  let e := ZMod.chineseRemainder (by decide : Nat.Coprime (179 ^ 2) 5)
  have h : e (index u i : ZMod (179 ^ 2 * 5)) = (u, i) := by
    unfold index
    rw [ZMod.natCast_zmod_val]
    exact e.apply_symm_apply _
  rw [map_natCast] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem index_nat (j : ℕ) : index j j = j % 160205 := by
  let e := ZMod.chineseRemainder (by decide : Nat.Coprime (179 ^ 2) 5)
  have he : ((j : Primary), (j : Slice)) = e (j : ZMod (179 ^ 2 * 5)) := by
    rw [map_natCast]; rfl
  change (e.symm ((j : Primary), (j : Slice))).val = _
  rw [he, e.symm_apply_apply, ZMod.val_natCast]
  rfl

/-- The indexed generator `A_{u,i}` of §7.1. -/
def letter (u : Primary) (i : Slice) : G := act (T b s ^ index u i) (A b s)

theorem letter_nat (h : Relations b s) (j : ℕ) :
    letter b s j j = act (T b s ^ j) (A b s) := by
  have he : T b s ^ j =
      (T b s ^ 160205) ^ (j / 160205) * T b s ^ (j % 160205) := by
    rw [← pow_mul, ← pow_add, add_comm, Nat.mod_add_div]
  rw [letter, index_nat, he, act_mul]
  exact congrArg _ ((period_A b s h).pow_left (j / 160205)).inv_mul_cancel.symm

/-- Translation by a power of `T`, including the first identity of (7.2). -/
theorem shift (h : Relations b s) (u : Primary) (i : Slice) (j : ℕ) :
    act (T b s ^ j) (letter b s u i) = letter b s (u + j) (i + j) := by
  have he := letter_nat b s h (index u i + j)
  rw [Nat.cast_add, Nat.cast_add, (index_cast u i).1, (index_cast u i).2,
    pow_add, act_mul] at he
  exact he.symm

/-- The second identity of (7.2). -/
theorem double (h : Relations b s) (u : Primary) (i : Slice) :
    act s (letter b s u i) = letter b s (2 * u) (2 * i) := by
  have he := letter_nat b s h (2 * index u i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_two,
    (index_cast u i).1, (index_cast u i).2, pow_mul] at he
  rw [he, letter]
  change act s ((T b s ^ index u i)⁻¹ * A b s * (T b s ^ index u i)) = _
  rw [map_mul, map_mul, map_inv, map_pow, act_T b s h,
    show act s (A b s) = A b s from h.fixed.inv_mul_cancel]
  rfl

theorem dilate (h : Relations b s) (u : Primary) (i : Slice) (n : ℕ) :
    act (s ^ n) (letter b s u i) = letter b s (2 ^ n * u) (2 ^ n * i) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_mul, one_mul, act, MulAut.conj_symm_apply, inv_one,
      one_mul, mul_one]
  | succ n ih =>
    rw [pow_succ s, act_mul, ih, double b s h,
      pow_succ' (2 : Primary), pow_succ' (2 : Slice), mul_assoc, mul_assoc]

theorem reflect (h : Relations b s) (u : Primary) (i : Slice) :
    act (s ^ 31862) (letter b s u i) = letter b s u (-i) := by
  rw [dilate b s h, reflection.1, reflection.2, one_mul, neg_one_mul]

/-- Arbitrary free word evaluated in a single slice, before passing to `L`. -/
def eval (i : Slice) : FreeGroup Primary →* G := FreeGroup.lift fun u => letter b s u i

def delta (i : Slice) : G := bracket (letter b s 0 i) (letter b s 1 i)

def relator (W : FreeGroup Primary) : G :=
  delta b s 0 * eval b s 1 W * (eval b s 0 W)⁻¹

private theorem eval_move {φ : MulAut G} {i j : Slice}
    (move : ∀ u, φ (letter b s u i) = letter b s u j) (W : FreeGroup Primary) :
    φ (eval b s i W) = eval b s j W := by
  induction W with
  | one => simp
  | of u => simp only [eval, FreeGroup.lift_apply_of, move]
  | inv_of u ih => rw [map_inv, map_inv, ih, map_inv]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv, map_mul]

/-- Transport the third relation without assuming the free letters commute. -/
theorem move_relator {W : FreeGroup Primary} (hR : relator b s W = 1)
    {φ : MulAut G} {i j : Slice}
    (move₀ : ∀ u, φ (letter b s u 0) = letter b s u i)
    (move₁ : ∀ u, φ (letter b s u 1) = letter b s u j) :
    delta b s i * eval b s j W * (eval b s i W)⁻¹ = 1 := by
  have e := congrArg φ hR
  simpa only [relator, delta, bracket, map_mul, map_inv, map_one, move₀,
    eval_move b s move₁, eval_move b s move₀] using e

/-- Two conjugates of (7.3) at each slice supply the hypotheses of `cancel_five`. -/
theorem separate (h : Relations b s) {W : FreeGroup Primary} (hR : relator b s W = 1) :
    (∀ i j, eval b s i W = eval b s j W) ∧ (∀ i, delta b s i = 1) := by
  apply cancel_five (delta b s) (fun i => eval b s i W)
  · intro i
    obtain ⟨n, _, hn, hi⟩ := translation 0 i
    refine move_relator b s hR (φ := act (T b s ^ n)) ?_ ?_
    · intro u
      rw [shift b s h, hn, hi, zero_add, add_zero]
    · intro u
      rw [shift b s h, hn, hi, add_zero, add_comm]
  · intro i
    obtain ⟨n, _, hn, hi⟩ := translation 0 i
    refine move_relator b s hR (φ := act (s ^ 31862 * T b s ^ n)) ?_ ?_
    · intro u
      rw [act_mul, reflect b s h, shift b s h, hn, hi, neg_zero, zero_add, add_zero]
    · intro u
      rw [act_mul, reflect b s h, shift b s h, hn, hi, add_zero, add_comm, sub_eq_add_neg]

/-- Applying an arbitrary affine transformation to the primary coordinate.  The
accompanying slice permutation is independent of that coordinate. -/
theorem realize_affine (h : Relations b s) {α : Primary} (hα : IsUnit α) (β : Primary) :
    ∃ φ : MulAut G, ∃ σ : Equiv.Perm Slice,
      ∀ u i, φ (letter b s u i) = letter b s (α * u + β) (σ i) := by
  obtain ⟨a, ha⟩ := exists_doubling hα
  obtain ⟨n, _, hn, hi⟩ := translation β 0
  let d : Sliceˣ := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
  refine ⟨act (s ^ a * T b s ^ n), (d ^ a).mulLeft, ?_⟩
  intro u i
  rw [act_mul, dilate b s h, shift b s h, ha, hn, hi, add_zero]
  change _ = letter b s _ (((d ^ a : Sliceˣ) : Slice) * i)
  rw [Units.val_pow_eq_pow_val, show (d : Slice) = 2 by simp [d]]

/-- Distinct residue classes give commuting generators in each slice (Lemma 7.1). -/
theorem cross (h : Relations b s) {W : FreeGroup Primary} (hR : relator b s W = 1)
    {u v : Primary} (huv : residue u ≠ residue v) (i : Slice) :
    Commute (letter b s u i) (letter b s v i) := by
  obtain ⟨φ, σ, hφ⟩ := realize_affine b s h (unit_of_ne_residue huv) u
  have hh := bracket_eq_one.mp ((separate b s h hR).2 (σ.symm i))
  simpa only [hφ, mul_zero, zero_add, mul_one, sub_add_cancel, Equiv.apply_symm_apply]
    using hh.map φ

/-- Agreement on every affine translate of the free word defining `Z`. -/
theorem agree (h : Relations b s) {W : FreeGroup Primary} (hR : relator b s W = 1)
    {α : Primary} (hα : IsUnit α) (β : Primary) (i j : Slice) :
    eval b s i (FreeGroup.map (fun u => α * u + β) W) =
      eval b s j (FreeGroup.map (fun u => α * u + β) W) := by
  obtain ⟨φ, σ, hφ⟩ := realize_affine b s h hα β
  have move (k : Slice) (w : FreeGroup Primary) :
      φ (eval b s k w) = eval b s (σ k) (FreeGroup.map (fun u => α * u + β) w) := by
    induction w with
    | one => simp
    | of u => simp [eval, hφ]
    | inv_of u ih => simp only [map_inv, ih]
    | mul u v hu hv => simp only [map_mul, hu, hv]
  have he := congrArg φ ((separate b s h hR).1 (σ.symm i) (σ.symm j))
  simpa only [move, Equiv.apply_symm_apply] using he

end S4Undecidability.Affine
