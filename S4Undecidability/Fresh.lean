module

public import S4Undecidability.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.End

/-!
# The fresh letter in Peng, §6.1, equation (6.2)

We do not need the full normal form theorem. Act on pairs: the right
factor moves the second coordinate, and the left factor acts on the
first coordinate only in the fiber above the identity.
-/

@[expose] public section

namespace S4Undecidability.Fresh

open Monoid.Coprod

variable {G H : Type*} [Group G] [Group H]

/-- A nonidentity element of the right factor commutes with no nonidentity
element of the left factor in the free product. -/
theorem bracket_inl_inr_eq_one_iff (w : G) (z : H) (hz : z ≠ 1) :
    bracket (inl w : Monoid.Coprod G H) (inr z) = 1 ↔ w = 1 := by
  classical
  rw [bracket_eq_one]
  constructor
  · intro h
    let left : G →* Function.End (G × H) :=
      { toFun := fun g p => (if p.2 = 1 then g * p.1 else p.1, p.2)
        map_one' := by
          funext p
          change (if p.2 = 1 then (1 : G) * p.1 else p.1, p.2) = p
          simp
        map_mul' := by
          intro a b
          funext p
          change (if p.2 = 1 then a * b * p.1 else p.1, p.2) =
            (if p.2 = 1 then a * (if p.2 = 1 then b * p.1 else p.1)
              else (if p.2 = 1 then b * p.1 else p.1), p.2)
          by_cases hp : p.2 = 1 <;> simp [hp, mul_assoc] }
    let right : H →* Function.End (G × H) :=
      { toFun := fun b p => (p.1, b * p.2)
        map_one' := by
          funext p
          change (p.1, (1 : H) * p.2) = p
          simp
        map_mul' := by
          intro a b
          funext p
          change (p.1, a * b * p.2) = (p.1, a * (b * p.2))
          rw [mul_assoc] }
    have hm := congrArg (lift left right) h.eq
    rw [map_mul, map_mul, lift_apply_inl, lift_apply_inr] at hm
    have hv := congrArg (fun f : Function.End (G × H) => (f (1, 1)).1) hm
    change (if z * 1 = 1 then w * 1 else 1) = (if (1 : H) = 1 then w * 1 else 1) at hv
    simpa [hz] using hv.symm
  · rintro rfl
    rw [map_one]
    exact Commute.one_left _

variable {X : Type*}

/-- Evaluate the old letters via `q` in the left factor, and the fresh
letter `none` as the generator of the infinite cyclic right factor. -/
def extend (q : FreeGroup X →* G) :
    FreeGroup (Option X) →* Monoid.Coprod G (Multiplicative ℤ) :=
  FreeGroup.lift fun
    | some x => inl (q (FreeGroup.of x))
    | none => inr (Multiplicative.ofAdd (1 : ℤ))

@[simp] theorem extend_old (q : FreeGroup X →* G) (w : FreeGroup X) :
    extend q (FreeGroup.map some w) = inl (q w) := by
  induction w with
  | one => simp
  | of i => simp [extend]
  | inv_of i ih => simp only [map_inv, ih]
  | mul a b ha hb => simp only [map_mul, ha, hb]

/-- Equation (6.2) expressed on the enlarged free alphabet. -/
theorem fresh_eq_one_iff (q : FreeGroup X →* G) (w : FreeGroup X) :
    extend q (bracket (FreeGroup.map some w) (FreeGroup.of none)) = 1 ↔ q w = 1 := by
  rw [map_bracket, extend_old]
  have hz : extend q (FreeGroup.of none) = inr (Multiplicative.ofAdd (1 : ℤ)) := by
    simp [extend]
  rw [hz]
  exact bracket_inl_inr_eq_one_iff _ _ (by decide)

end S4Undecidability.Fresh
