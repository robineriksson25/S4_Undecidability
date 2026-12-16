module

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime

/-!
# The index arithmetic and separation of five slices in Peng §7
-/

@[expose] public section

namespace S4Undecidability.Slices

abbrev Primary := ZMod (179 ^ 2)

abbrev Slice := ZMod 5

/-- 2 as a unit in the primary coordinates. -/
def two : Primaryˣ := ZMod.unitOfCoprime 2 (by decide)

@[simp] theorem two_val : (two : Primary) = 2 := by simp [two]

theorem prime179 : Nat.Prime 179 := by norm_num

theorem card_units : Nat.card Primaryˣ = 31862 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow prime179
    (by decide : 0 < 2)]
  rfl

theorem two_pow_178 : (2 : Primary) ^ 178 = 8951 := by
  rw [← @Nat.cast_two Primary _, ← Nat.cast_pow]
  decide +kernel

theorem two_pow_89 : (2 : Primary) ^ 89 = 27565 := by
  rw [← @Nat.cast_two Primary _, ← Nat.cast_pow]
  decide +kernel

/-- Check all three prime divisors of 31862 without enumerating the unit group. -/
theorem order_two : orderOf two = 31862 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← card_units]
    exact pow_card_eq_one'
  intro p hp hd
  rw [show 31862 = 2 * 89 * 179 by rfl, hp.dvd_mul, hp.dvd_mul] at hd
  have h : p = 2 ∨ p = 89 ∨ p = 179 := by
    rcases hd with (h | h) | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp prime179).mp h))
  intro he
  have eq := congrArg (fun x : Primaryˣ => (x : Primary)) he
  simp only [Units.val_pow_eq_pow_val, two_val, Units.val_one] at eq
  rcases h with rfl | rfl | rfl
  · rw [show 31862 / 2 = 89 * 179 by rfl, pow_mul, two_pow_89,
      ← show ((27565 : ℕ) : Primary) = 27565 by simp, ← Nat.cast_pow] at eq
    exact (by decide +kernel : ((27565 ^ 179 : ℕ) : Primary) ≠ 1) eq
  · rw [show 31862 / 89 = 2 * 179 by rfl, pow_mul, ← @Nat.cast_two Primary _, ← Nat.cast_pow,
      ← Nat.cast_pow] at eq
    exact (by decide +kernel : (((2 ^ 2) ^ 179 : ℕ) : Primary) ≠ 1) eq
  · rw [show 31862 / 179 = 178 by rfl, two_pow_178] at eq
    exact (by decide +kernel : (8951 : Primary) ≠ 1) eq

/-- Every unit is induced by a nonnegative power of the doubling action. -/
theorem exists_doubling {u : Primary} (hu : IsUnit u) : ∃ a : ℕ, (2 : Primary) ^ a = u := by
  classical
  have htop : Subgroup.zpowers two = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_eq_fintype_card, Fintype.card_zpowers, order_two, card_units]
  have hm : hu.unit ∈ Subgroup.zpowers two := htop.ge (Subgroup.mem_top _)
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr hm
  refine ⟨n, ?_⟩
  simpa using congrArg (fun x : Primaryˣ => (x : Primary)) hn

/-- Equation (7.1). -/
theorem reflection : (2 : Primary) ^ 31862 = 1 ∧ (2 : Slice) ^ 31862 = -1 := by
  constructor
  · have he := pow_orderOf_eq_one two
    rw [order_two] at he
    simpa using congrArg (fun x : Primaryˣ => (x : Primary)) he
  · rw [show 31862 = 4 * 7965 + 2 by rfl, pow_add, pow_mul, show (2 : Slice) ^ 4 = 1 by
        decide +kernel, one_pow, one_mul]
    decide +kernel

/-- The coordinate map used to test which free factor contains a letter. -/
def residue : Primary →+* ZMod 179 := ZMod.castHom (by decide : 179 ∣ 179 ^ 2) _

theorem unit_of_ne_residue {u v : Primary} (h : residue u ≠ residue v) : IsUnit (v - u) := by
  rw [← ZMod.natCast_zmod_val (v - u), ZMod.isUnit_natCast_iff_not_dvd_pow prime179
    (by decide : 0 < 2)]
  intro hd
  have hh := (ZMod.natCast_eq_zero_iff _ 179).mpr hd
  apply h
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  simpa only [residue, ZMod.castHom_apply, ZMod.cast_eq_val] using hh

/-- The simultaneous translation in the two coordinates has a literal representative
strictly below `N`, which is needed to write down actual words. -/
theorem translation (u : Primary) (i : Slice) :
    ∃ j : ℕ, j < 160205 ∧ (j : Primary) = u ∧ (j : Slice) = i := by
  let e := ZMod.chineseRemainder (by decide : Nat.Coprime (179 ^ 2) 5)
  let j := e.symm (u, i)
  have hj : e (j.val : ZMod (179 ^ 2 * 5)) = (u, i) := by
    rw [ZMod.natCast_zmod_val]
    exact e.apply_symm_apply _
  rw [map_natCast] at hj
  exact ⟨j.val, j.val_lt, congrArg Prod.fst hj, congrArg Prod.snd hj⟩

variable {G : Type*} [Group G]

/-- The two relators at each slice force both the identifications and the local
commutators. Crucially, the elements `W i` are never reordered. -/
theorem cancel_five (δ W : Slice → G)
    (plus : ∀ i, δ i * W (i + 1) * (W i)⁻¹ = 1)
    (minus : ∀ i, δ i * W (i - 1) * (W i)⁻¹ = 1) :
    (∀ i j, W i = W j) ∧ (∀ i, δ i = 1) := by
  have step (i : Slice) : W (i + 1) = W (i - 1) :=
    mul_left_cancel (mul_right_cancel ((plus i).trans (minus i).symm))
  have hw (i : Slice) : W i = W 0 := by
    have cases5 : ∀ j : Slice, j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 1 ∨ j = 3 := by decide +kernel
    have h₂ : W 2 = W 0 := step 1
    have h₄ : W 4 = W 0 := (show W 4 = W 2 from step 3).trans h₂
    have h₁ : W 1 = W 0 := (show W 1 = W 4 from step 0).trans h₄
    have h₃ : W 3 = W 0 := (show W 3 = W 1 from step 2).trans h₁
    rcases cases5 i with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact h₂
    · exact h₄
    · exact h₁
    · exact h₃
  refine ⟨fun i j => (hw i).trans (hw j).symm, fun i => ?_⟩
  simpa only [hw (i + 1), hw i, mul_inv_cancel_right] using plus i

end S4Undecidability.Slices
