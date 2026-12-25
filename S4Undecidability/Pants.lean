module

public import S4Undecidability.Dehn
public import S4Undecidability.Summand

/-! # The group of the pair of pants times a circle, and the three fillings

The input for the surface is an identification of its fundamental group
with the free group on the first two boundary loops. The third boundary
word is (kl)⁻¹. This file establishes the presentation change and passage
through the three filling maps, not the existence of the underlying charts.
-/

@[expose] public section

namespace S4Undecidability.Pants

open Lift Lift.Letter
open FreeGroup (of)
open OAI.AlgebraicTopology.VanKampen
open Subgroup

abbrev Product := FreeGroup Bool × Multiplicative ℤ

def images : Letter → Product
  | k => (of false,1)
  | l => (of true,1)
  | h => ((of false * of true)⁻¹,1)
  | f => (1,Multiplicative.ofAdd 1)

def read : FreeGroup Letter →* Product := FreeGroup.lift images

def base : Set (FreeGroup Letter) :=
  {of k * of f * (of f * of k)⁻¹, of l * of f * (of f * of l)⁻¹,
    of h * of f * (of f * of h)⁻¹, of k * of l * of h}

abbrev quotient := PresentedGroup base
abbrev qmap := PresentedGroup.mk base

private def generator (a : Letter) : quotient := qmap (of a)

private theorem fiber (x : quotient) : Commute x (generator f) := by
  rw [← mem_centralizer_singleton_iff]
  apply PresentedGroup.generated_by
  intro i
  rw [mem_centralizer_singleton_iff]
  have law (a : Letter) (ha : of a * of f * (of f * of a)⁻¹ ∈ base) :
      Commute (generator a) (generator f) := by
    have h := PresentedGroup.one_of_mem ha
    rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at h
    exact h
  cases i with
  | f => exact Commute.refl _
  | k => exact law _ (by simp [base])
  | l => exact law _ (by simp [base])
  | h => exact law _ (by simp [base])

private def letters (i : Bool) : quotient := if i then generator l else generator k

private def back : Product →* quotient :=
  (FreeGroup.lift letters).noncommCoprod (zpowersHom _ (generator f))
    fun _ n => (fiber _).zpow_right n.toAdd

private theorem back_val (w : FreeGroup Bool) (n : Multiplicative ℤ) :
    back (w,n) = FreeGroup.lift letters w * generator f ^ n.toAdd := rfl

private theorem back_read (w : FreeGroup Letter) : back (read w) = qmap w := by
  have h : back.comp read = qmap := by
    apply FreeGroup.ext_hom
    intro a
    have e : generator k * generator l * generator .h = 1 := by
      unfold generator
      rw [← map_mul, ← map_mul]
      exact PresentedGroup.one_of_mem (by simp [base])
    rw [MonoidHom.comp_apply, read, FreeGroup.lift_apply_of]
    change back (images a) = generator a
    cases a <;> simp only [images, back_val, map_mul, map_inv, FreeGroup.lift_apply_of,
      letters, map_one] <;> simp
    exact (eq_inv_of_mul_eq_one_right e).symm
  exact DFunLike.congr_fun h w

theorem kernel : read.ker = normalClosure base := by
  apply le_antisymm
  · intro w hw
    rw [← PresentedGroup.mk_eq_one_iff]
    change qmap w = 1
    rw [← back_read, MonoidHom.mem_ker.mp hw, map_one]
  · apply normalClosure_le_normal
    intro w hw
    change read w = 1
    simp only [base, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp [read, images, Prod.ext_iff]

theorem surjective : Function.Surjective read := by
  have first (w : FreeGroup Bool) :
      read (FreeGroup.map (fun b => if b then l else k) w) = (w,1) := by
    induction w with
    | one => rw [map_one, map_one]; rfl
    | of a => cases a <;> simp [read,images]
    | inv_of _ ih => rw [map_inv, map_inv, ih]; simp
    | mul _ _ a b => rw [map_mul, map_mul, a, b]; simp
  rintro ⟨w,n⟩
  refine ⟨FreeGroup.map (fun b => if b then l else k) w * of f ^ n.toAdd, ?_⟩
  rw [map_mul, first, map_zpow]
  simp [read, images, ← ofAdd_zsmul]

inductive Port
  | first | second | third

def slopeWord (q : ℕ) (β : ℤ) : Port → FreeGroup Letter
  | .first => of k ^ 2 * (of f)⁻¹
  | .second => of l ^ 3 * ((of f)⁻¹)⁻¹
  | .third => of h ^ q * (of f ^ β)⁻¹

theorem rels (q : ℕ) (β : ℤ) : base ∪ Set.range (slopeWord q β) = relators q β := by
  ext w
  simp only [base, relators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range]
  constructor
  · rintro ((h₁ | h₂ | h₃ | h₄) | ⟨i,rfl⟩)
    · exact .inl h₁
    · exact .inr (.inl h₂)
    · exact .inr (.inr (.inl h₃))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h₄)))))
    · cases i <;> simp [slopeWord]
  · rintro (h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇)
    · exact .inl (.inl h₁)
    · exact .inl (.inr (.inl h₂))
    · exact .inl (.inr (.inr (.inl h₃)))
    · exact .inr ⟨.first,h₄.symm⟩
    · exact .inr ⟨.second,h₅.symm⟩
    · exact .inr ⟨.third,h₆.symm⟩
    · exact .inl (.inr (.inr (.inr h₇)))

variable {Y : Type} [TopologicalSpace Y] (P : StarCover Port Unit Y)

/-- The three slope conditions give precisely the group used in Lemma 3.1. -/
theorem filling_group (e : Product ≃* P.CenterGroup) (q : ℕ) (β : ℤ)
    (onto : ∀ i, Function.Surjective (P.right i P.preferred))
    (mer : Dehn.Meridians P (e.toMonoidHom.comp read) (slopeWord q β)) :
    Nonempty (FundamentalGroup Y P.basepoint ≃* FillingGroup q β) := by
  have he : (e.toMonoidHom.comp read).ker = normalClosure base := by
    rw [← kernel]
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, map_eq_one_iff e e.injective]
  have hs : Function.Surjective (e.toMonoidHom.comp read) := e.surjective.comp surjective
  obtain ⟨iso,_⟩ := Dehn.presentation P _ base _ hs he onto mer
  rw [rels] at iso
  exact ⟨(MulEquiv.inv' _).trans iso⟩

end S4Undecidability.Pants
