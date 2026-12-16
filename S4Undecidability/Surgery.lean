module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group

/-!
# The algebra of the three-dimensional fillings (Peng, §3)

This does not construct a manifold or prove that the distinguished element has infinite
order. It proves the generation statement (3.1) directly from the filling relations.
Conjugation is on the right: `k ^ (h ^ a)` in the paper means `(h ^ a)⁻¹ * k * (h ^ a)`.
-/

public section

namespace S4Undecidability.Surgery

open Subgroup

variable {H G : Type*} [Group H] [Group G]
variable {h k l f : H} {q : ℕ} {β : ℤ}

/-- Algebraic data after filling the three boundary tori. The sign condition is
the unimodularity of the relation matrix (3.2). -/
structure Filling (h k l f : H) (q : ℕ) (β : ℤ) : Prop where
  generators : closure ({h, k} : Set H) = ⊤
  central : ∀ x : H, Commute f x
  square : k ^ 2 = f
  cube : l ^ 3 = f⁻¹
  fiber : h ^ q = f ^ β
  boundary : k * l * h = 1
  sign : (q : ℤ) + 6 * β = 1 ∨ (q : ℤ) + 6 * β = -1

theorem Filling.period (Y : Filling h k l f q β) (x : H) : Commute (h ^ q) x := by
  rw [Y.fiber]
  exact (Y.central x).zpow_left β

/-- In any image where the two generators commute, the filling relations give
`k = h⁻³`, then `h^(q + 6β) = 1`. This avoids a separate determinant calculation. -/
theorem Filling.trivial_of_commute (Y : Filling h k l f q β) (φ : H →* G)
    (hc : Commute (φ h) (φ k)) : ∀ x, φ x = 1 := by
  have hl : φ l = (φ k)⁻¹ * (φ h)⁻¹ := by
    have rel := congrArg φ Y.boundary
    rw [map_mul, map_mul, map_one, mul_eq_one_iff_eq_inv] at rel
    exact (inv_mul_eq_iff_eq_mul.mpr rel.symm).symm
  have h3 : φ h ^ 3 * φ k ^ 3 = φ k ^ 2 := by
    calc
      _ = ((φ l)⁻¹) ^ 3 := by rw [hl, mul_inv_rev, inv_inv, inv_inv, hc.mul_pow]
      _ = _ := by rw [inv_pow, ← map_pow, Y.cube, map_inv, inv_inv, ← map_pow, Y.square]
  have hk : φ k = φ h ^ (-3 : ℤ) := by
    have t : φ h ^ 3 = (φ k)⁻¹ := by
      calc
        _ = φ h ^ 3 * φ k ^ 3 * (φ k ^ 3)⁻¹ := by group
        _ = _ := by rw [h3]; group
    rw [zpow_neg, show φ h ^ (3 : ℤ) = φ h ^ (3 : ℕ) from zpow_natCast _ 3, t, inv_inv]
  have hf : φ f = φ h ^ (-6 : ℤ) := by rw [← Y.square, map_pow, hk]; group
  have ht : φ h ^ ((q : ℤ) + 6 * β) = 1 := by
    rw [zpow_add, zpow_natCast, ← map_pow, Y.fiber, map_zpow, hf, ← zpow_mul,
      neg_mul, zpow_neg, inv_mul_cancel]
  have hh : φ h = 1 := by
    rcases Y.sign with hs | hs <;> simpa [hs] using ht
  have hker : (⊤ : Subgroup H) ≤ φ.ker := by
    rw [← Y.generators, closure_le, Set.pair_subset_iff]
    exact ⟨hh, by change φ k = 1; rw [hk, hh, one_zpow]⟩
  exact fun x => hker (mem_top x)

/-- The differences in (3.1), using the paper's right-conjugation convention. -/
def difference (h k : H) (a : ℤ) : H := (h ^ a)⁻¹ * k * (h ^ a) * k⁻¹

private theorem normalizes_of_generators (d : ℤ → H) (g : H)
    (pos : ∀ a, g * d a * g⁻¹ ∈ closure (Set.range d))
    (neg : ∀ a, g⁻¹ * d a * g ∈ closure (Set.range d)) :
    g ∈ normalizer (closure (Set.range d) : Set H) := by
  let D := closure (Set.range d)
  have extend (y : H) (hy : ∀ a, y * d a * y⁻¹ ∈ D) :
      ∀ x ∈ D, y * x * y⁻¹ ∈ D := by
    have le : D ≤ D.comap (MulAut.conj y).toMonoidHom := by
      apply (closure_le _).mpr
      rintro _ ⟨a, rfl⟩
      exact hy a
    exact fun _ hx => le hx
  apply mem_normalizer_iff.mpr
  intro x
  refine ⟨extend g pos x, fun hx => ?_⟩
  have back := extend g⁻¹ (by simpa using neg) _ hx
  simpa [mul_assoc] using back

/-- The subgroup of differences really is normal, not just normally generating.
Centrality of `k²` allows conjugation by `k` to invert each generator. -/
theorem Filling.differences_normal (Y : Filling h k l f q β) :
    (closure (Set.range (difference h k))).Normal := by
  let d := difference h k
  let D := closure (Set.range d)
  have mem (a : ℤ) : d a ∈ D := subset_closure (Set.mem_range_self a)
  have shift (a b : ℤ) : (h ^ b)⁻¹ * d a * h ^ b = d (a + b) * (d b)⁻¹ := by
    unfold d difference
    group
  have invert (a : ℤ) : k⁻¹ * d a * k = (d a)⁻¹ := by
    let K := (h ^ a)⁻¹ * k * h ^ a
    have sq : K ^ 2 = k ^ 2 := by
      calc
        _ = (h ^ a)⁻¹ * k ^ 2 * h ^ a := by rw [pow_two, pow_two]; unfold K; group
        _ = _ := by rw [Y.square, mul_assoc, (Y.central (h ^ a)).eq, inv_mul_cancel_left]
    calc
      _ = k⁻¹ * K ^ 2 * K⁻¹ := by rw [pow_two]; unfold d difference K; group
      _ = _ := by rw [sq]; unfold d difference K; group
  apply normalizer_eq_top_iff.mp
  rw [← top_le_iff, ← Y.generators, closure_le, Set.pair_subset_iff]
  constructor
  · apply normalizes_of_generators d h
    · intro a
      rw [show h * d a * h⁻¹ = d (a + -1) * (d (-1))⁻¹ by simpa using shift a (-1)]
      exact D.mul_mem (mem _) (D.inv_mem (mem _))
    · intro a
      rw [show h⁻¹ * d a * h = d (a + 1) * (d 1)⁻¹ by simpa using shift a 1]
      exact D.mul_mem (mem _) (D.inv_mem (mem _))
  · apply normalizes_of_generators d k
    · intro a
      have eq : k * d a * k⁻¹ = (d a)⁻¹ := by
        calc
          _ = k * (k⁻¹ * d a * k)⁻¹ * k⁻¹ := by rw [invert, inv_inv]
          _ = _ := by group
      rw [eq]
      exact D.inv_mem (mem _)
    · intro a
      rw [invert]
      exact D.inv_mem (mem _)

/-- Peng (3.1): the differences generate the whole group. -/
theorem Filling.differences_generate (Y : Filling h k l f q β) :
    closure (Set.range (difference h k)) = ⊤ := by
  let D := closure (Set.range (difference h k))
  let _ : D.Normal := Y.differences_normal
  let π := QuotientGroup.mk' D
  have hd : π (difference h k 1) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_closure (Set.mem_range_self _))
  have hc : Commute (π h) (π k) := by
    rw [difference, zpow_one, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul] at hd
    exact hd.symm
  exact eq_top_iff.mpr fun x _ =>
    (QuotientGroup.eq_one_iff x).mp (Y.trivial_of_commute π hc x)

/-- The same generators suffice in any homomorphic image, including non-injective
images of vertex groups in §4. -/
theorem Filling.image_generated (Y : Filling h k l f q β) (φ : H →* G) :
    φ.range = closure (Set.range fun a : ℤ => (φ h ^ a)⁻¹ * φ k * (φ h ^ a) * (φ k)⁻¹) := by
  rw [← Subgroup.map_top, ← Y.differences_generate, MonoidHom.map_closure, ← Set.range_comp]
  simp only [Function.comp_def, difference, map_mul, map_inv, map_zpow]

end S4Undecidability.Surgery
