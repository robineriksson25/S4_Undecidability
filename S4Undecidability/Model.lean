module

public import S4Undecidability.Symmetry
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# A model detecting extra identifications (Peng, Lemma 7.2)

Use the full automorphism group of the amalgam instead of first presenting Δ.
Mathlib's semidirect product acts by left conjugation, so the elements representing
T and s use the **inverses** of the translation and doubling automorphisms.
-/

@[expose] public section

namespace S4Undecidability.Model

open Slices Symmetry Factors Intersection

variable (W : FreeGroup Primary)

/-- The semidirect product of the five-fold amalgam and its automorphism group. -/
abbrev M := J W ⋊[MonoidHom.id (MulAut (J W))] MulAut (J W)

def embed : J W →* M W := SemidirectProduct.inl

theorem embed_injective : Function.Injective (embed W) :=
  SemidirectProduct.inl_injective

def right : MulAut (J W) →* M W := SemidirectProduct.inr

def t : M W := (right W (tau W))⁻¹

def s : M W := (right W (sigma W))⁻¹

def a : M W := embed W (gen W 0 0)

def b : M W := a W * t W

/-- The right conjugation convention in the model. -/
theorem act_embed (g : MulAut (J W)) (x : J W) :
    Affine.act ((right W g)⁻¹) (embed W x) = embed W (g x) := by
  rw [Affine.act, MulAut.conj_symm_apply, inv_inv, ← map_inv (right W)]
  exact (SemidirectProduct.inl_aut (φ := MonoidHom.id (MulAut (J W))) g x).symm

theorem fixed : Affine.act (s W) (a W) = a W := by
  rw [s, a, act_embed, sigma_gen, mul_zero, mul_zero]

theorem doubled : Affine.act (s W) (t W) = t W ^ 2 := by
  rw [s, t, Affine.act, MulAut.conj_symm_apply, inv_inv, ← map_inv, ← map_inv,
    ← map_mul, ← map_mul, ← map_pow]
  apply congrArg (right W)
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_pow]
    using congrArg Inv.inv (sigma_tau W)

private theorem inv_image_pow {G H : Type*} [Group G] [Group H] (f : G →* H)
    (g : G) (n : ℕ) (h : g ^ n = 1) : (f g)⁻¹ ^ n = 1 := by
  rw [inv_pow, ← map_pow, h, map_one, inv_one]

theorem periodic : t W ^ 160205 = 1 :=
  inv_image_pow (right W) (tau W) 160205 (tau_pow W)

private theorem bracket_of_action {G : Type*} [Group G] {x y z : G}
    (hx : Affine.act z x = x) (hy : Affine.act z y = y ^ 2) :
    Affine.T (x * y) z = y := by
  change (x * y)⁻¹ * z⁻¹ * (x * y) * z = y
  rw [mul_assoc _ _ z, mul_assoc, ← mul_assoc z⁻¹]
  change (x * y)⁻¹ * Affine.act z (x * y) = y
  rw [map_mul, hx, hy, pow_two, ← mul_assoc x, inv_mul_cancel_left]

theorem eval_T : Affine.T (b W) (s W) = t W :=
  bracket_of_action (fixed W) (doubled W)

theorem eval_A : Affine.A (b W) (s W) = a W := by
  rw [Affine.A, eval_T, b, mul_inv_cancel_right]

/-- The two relations of the intermediate group B*. -/
theorem relations : Affine.Relations (b W) (s W) := by
  constructor
  · rw [eval_A]
    have h := fixed W
    rw [Affine.act, MulAut.conj_symm_apply, mul_assoc, inv_mul_eq_iff_eq_mul] at h
    exact h.symm
  · rw [eval_T, periodic]
    exact Commute.one_right _

theorem eval_letter (u : Primary) (i : Slice) :
    Affine.letter (b W) (s W) u i = embed W (gen W u i) := by
  rw [Affine.letter, eval_A, eval_T, a, t, inv_pow, ← map_pow, act_embed, tau_pow_gen,
    zero_add, zero_add, (Affine.index_cast u i).1, (Affine.index_cast u i).2]

/-- In the model the word in slice i evaluates exactly to its image in the amalgam. -/
theorem eval (i : Slice) (w : FreeGroup Primary) :
    Affine.eval (b W) (s W) i w = embed W (slice (Z W) i (project w)) := by
  have he : Affine.eval (b W) (s W) i =
      (embed W).comp ((slice (Z W) i).comp project) := by
    apply FreeGroup.ext_hom
    intro u
    rw [Affine.eval, FreeGroup.lift_apply_of, eval_letter]
    rfl
  exact DFunLike.congr_fun he w

theorem eval_delta (i : Slice) : Affine.delta (b W) (s W) i = 1 := by
  rw [Affine.delta, bracket_eq_one, eval_letter, eval_letter]
  apply Commute.map
  unfold gen
  apply Commute.map
  rw [project_of, project_of]
  apply Pi.mulSingle_commute
  rw [map_zero, map_one]
  decide

/-- The common copy of the orbit generator kills the remaining relator. -/
theorem relator : Affine.relator (b W) (s W) W = 1 := by
  rw [Affine.relator, eval_delta, one_mul, mul_inv_eq_one, eval, eval]
  apply congrArg (embed W)
  exact (slice_eq_iff (Z W) (by decide : (1 : Slice) ≠ 0) _ _).mpr ⟨rfl, project_mem W⟩

end S4Undecidability.Model
