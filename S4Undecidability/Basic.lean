module

public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.Hom.Defs

/-! Shared conventions for Peng, §1.2. -/

@[expose] public section

namespace S4Undecidability

variable {G H : Type*} [Group G] [Group H]

/-- Peng's right commutator, with inverses *first*. -/
def bracket (x y : G) : G := x⁻¹ * y⁻¹ * x * y

theorem bracket_eq_one {x y : G} : bracket x y = 1 ↔ Commute x y := by
  rw [bracket, ← mul_inv_rev, mul_assoc, inv_mul_eq_one]
  exact eq_comm

@[simp] theorem map_bracket (f : G →* H) (x y : G) :
    f (bracket x y) = bracket (f x) (f y) := by
  simp [bracket]

end S4Undecidability
