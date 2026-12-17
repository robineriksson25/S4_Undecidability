module

public import S4Undecidability.Three
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Abelianization of the literal words in Peng (7.3)

Every indexed letter is conjugate to the same A. Thus even before taking
the quotient B, the difference between two copies of a word vanishes in
every abelian image, as does the extra commutator in the third relator.
-/

public section

namespace S4Undecidability.Three

open Slices

section Abelian

variable {G : Type*} [CommGroup G]

private theorem abelian (x y : G) : Commute x y := mul_comm x y

/-- In an abelian target the conjugating powers have no effect. -/
theorem eval_eq (x y : G) (i j : Slice) : Affine.eval x y i = Affine.eval x y j := by
  apply FreeGroup.ext_hom
  intro u
  simp only [Affine.eval, FreeGroup.lift_apply_of, Affine.letter, Affine.act,
    MulAut.conj_symm_apply]
  exact (Commute.inv_mul_cancel (abelian _ _)).trans
    (Commute.inv_mul_cancel (abelian _ _)).symm

variable (f : FreeGroup Bool →* G)

theorem map_R (W : FreeGroup Primary) : f (R W) = 1 := by
  rw [R, map_relator, Affine.relator, Affine.delta, bracket_eq_one.mpr (abelian _ _),
    one_mul, eval_eq _ _ 1 0, mul_inv_cancel]

theorem map_U (w : FreeGroup Primary) : f (U w) = 1 := by
  rw [U, map_mul, map_inv, map_eval, map_eval, eval_eq _ _ 0 1, mul_inv_cancel]

end Abelian

/-- In particular the required exponent-sum condition on R in Proposition 5.1. -/
theorem R_mem_commutator (W : FreeGroup Primary) : R W ∈ commutator (FreeGroup Bool) := by
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  exact map_R _ W

theorem U_mem_commutator (w : FreeGroup Primary) : U w ∈ commutator (FreeGroup Bool) := by
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  exact map_U _ w

end S4Undecidability.Three
