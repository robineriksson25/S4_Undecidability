module

public import S4Undecidability.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-!
# A path detecting trivial words (Peng, Lemma 5.2)

We work with a generator and a copy for each index, plus one vertex e.
For the paper take two indices b,s with copies c,d and words T^N,A.
The infinite-order direction uses a permutation action instead of (5.3).
-/

@[expose] public section

namespace S4Undecidability.Path

open FreeGroup (of)
open Subgroup

variable {X : Type} (W : X → FreeGroup X) (R : FreeGroup X)

/-- The relators of B, including the last relation R. -/
def baseRels : Set (FreeGroup X) :=
  {r | (∃ i, r = bracket (of i) (W i)) ∨ r = R}

abbrev B := PresentedGroup (baseRels W R)

/-- Two copies of the alphabet and the middle vertex. -/
inductive Vertex (X : Type) where
  | orig (i : X)
  | copy (i : X)
  | mid

open Vertex

def incl : FreeGroup X →* FreeGroup (Vertex X) := FreeGroup.map orig

/-- Exactly the families in (5.2). Commutation of e with the copies is
written with e first (equivalent to the reverse relation). -/
def pathRels : Set (FreeGroup (Vertex X)) :=
  {r | (∃ i, r = bracket (of (orig i)) (of (copy i))) ∨
       (∃ i j, i ≠ j ∧ r = bracket (of (orig i)) (of (copy j) * (of (orig j))⁻¹)) ∨
       (∃ i, r = bracket (of (copy i)) (incl (W i))) ∨
       (∃ i, r = bracket (of mid) (of (copy i))) ∨
       r = bracket (of mid) (incl R)}

abbrev K := PresentedGroup (pathRels W R)

def eval : FreeGroup X →* K W R := (PresentedGroup.mk (pathRels W R)).comp incl

def middle : K W R := PresentedGroup.of mid

def detect (U : FreeGroup X) := bracket (middle W R) (eval W R U)

section Transport

variable {G : Type*} [Group G] (f g : FreeGroup X →* G)

/-- Products of the copy letters differ from the original words by
elements centralizing every original word. No injectivity is used. -/
private theorem copies (h : ∀ i j, Commute (f (of i)) (g (of j) * (f (of j))⁻¹))
    (v : FreeGroup X) : ∃ d : G, g v = d * f v ∧ ∀ u, Commute (f u) d := by
  induction v with
  | one => exact ⟨1, by simp, fun _ => Commute.one_right _⟩
  | of j =>
    refine ⟨_, (inv_mul_cancel_right (g (of j)) (f (of j))).symm, ?_⟩
    intro u
    induction u with
    | one => rw [map_one]; exact Commute.one_left _
    | of i => exact h i j
    | inv_of i ih => rw [map_inv]; exact ih.inv_left
    | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | inv_of i ih =>
    obtain ⟨d, hd, hc⟩ := ih
    refine ⟨d⁻¹, ?_, fun u => (hc u).inv_right⟩
    rw [map_inv, map_inv, hd, mul_inv_rev, (hc _).inv_inv.eq]
  | mul a b ha hb =>
    obtain ⟨d, hd, hd'⟩ := ha
    obtain ⟨e, he, he'⟩ := hb
    refine ⟨d * e, ?_, fun u => (hd' u).mul_right (he' u)⟩
    rw [map_mul, map_mul, hd, he, mul_assoc, ← mul_assoc (f a), (he' a).eq,
      mul_assoc, mul_assoc]

private theorem transport (h : ∀ i j, Commute (f (of i)) (g (of j) * (f (of j))⁻¹))
    (v u : FreeGroup X) : g v * f u * (g v)⁻¹ = f v * f u * (f v)⁻¹ := by
  obtain ⟨d, hd, hc⟩ := copies f g h v
  rw [hd, ← (hc v).eq, mul_inv_rev, mul_assoc (f v) d (f u), ← (hc u).eq]
  group

private theorem trivial_case (e : G)
    (h : ∀ i j, Commute (f (of i)) (g (of j) * (f (of j))⁻¹))
    (hw : ∀ i, Commute (g (of i)) (f (W i)))
    (he : ∀ i, Commute e (g (of i))) (hr : Commute e (f R))
    {U : FreeGroup X} (hu : PresentedGroup.mk (baseRels W R) U = 1) :
    Commute e (f U) := by
  have rel (i : X) : Commute (f (of i)) (f (W i)) := by
    have hc := transport f g h (of i) (W i)
    rw [(hw i).eq, mul_inv_cancel_right] at hc
    exact (mul_inv_eq_iff_eq_mul.mp hc.symm)
  have all (v : FreeGroup X) : Commute e (g v) := by
    induction v with
    | one => rw [map_one]; exact Commute.one_right _
    | of i => exact he i
    | inv_of i ih => rw [map_inv]; exact ih.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  have le : normalClosure (baseRels W R) ≤ (centralizer {e}).comap f := by
    apply (closure_le _).mpr
    intro x hx
    obtain ⟨r, hr', hx'⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨v, rfl⟩ := isConj_iff.mp hx'
    change f (v * r * v⁻¹) ∈ centralizer {e}
    rw [mem_centralizer_singleton_iff, map_mul, map_mul, map_inv]
    rcases hr' with ⟨i, rfl⟩ | rfl
    · rw [map_bracket, bracket_eq_one.mpr (rel i), mul_one, mul_inv_cancel]
      exact Commute.one_left _
    · rw [← transport f g h]
      exact ((all v).mul_right hr |>.mul_right (all v).inv_right).symm
  exact (mem_centralizer_singleton_iff.mp (le (PresentedGroup.mk_eq_one_iff.mp hu))).symm

end Transport

/-- The trivial direction holds already in the presented group K itself. -/
theorem detect_one {U : FreeGroup X} (hu : PresentedGroup.mk (baseRels W R) U = 1) :
    detect W R U = 1 := by
  let p := PresentedGroup.mk (pathRels W R)
  let g := p.comp (FreeGroup.map (@copy X))
  have rel {x y} (h : bracket x y ∈ pathRels W R) : Commute (p x) (p y) :=
    bracket_eq_one.mp ((map_bracket p x y).symm.trans (PresentedGroup.one_of_mem h))
  have orig_eq (i : X) : eval W R (of i) = p (of (orig i)) := by
    simp [eval, incl, p]
  have copy_eq (i : X) : g (of i) = p (of (copy i)) := by simp [g]
  apply bracket_eq_one.mpr
  refine trivial_case W R (eval W R) g (middle W R) ?_ ?_ ?_ ?_ hu
  · intro i j
    rw [orig_eq, copy_eq, orig_eq]
    by_cases hij : i = j
    · subst j
      exact (rel (.inl ⟨i, rfl⟩)).mul_right (Commute.inv_right_self _)
    · rw [← map_inv, ← map_mul]
      exact rel (.inr (.inl ⟨i, j, hij, rfl⟩))
  · intro i
    rw [copy_eq]
    exact rel (.inr (.inr (.inl ⟨i, rfl⟩)))
  · intro i
    rw [copy_eq]
    exact rel (.inr (.inr (.inr (.inl ⟨i, rfl⟩))))
  · exact rel (.inr (.inr (.inr (.inr rfl))))

section Model

variable {G : Type} [Group G]

/-- Left translations on the group coordinate, preserving the integer label. -/
private def left : G →* Equiv.Perm (G × ℤ) where
  toFun a :=
    { toFun p := (a * p.1, p.2)
      invFun p := (a⁻¹ * p.1, p.2)
      left_inv := by rintro ⟨x,n⟩; simp
      right_inv := by rintro ⟨x,n⟩; simp }
  map_one' := by ext p <;> simp
  map_mul' := by intros; ext p <;> simp [mul_assoc]

private def diagonal (a : G) : Equiv.Perm (G × ℤ) :=
  (MulAut.conj a).toEquiv.prodCongr (Equiv.refl ℤ)

/-- A lamp at the identity: shift exactly one fiber by one unit. -/
private noncomputable def lamp (G : Type) [Group G] : Equiv.Perm (G × ℤ) := by
  classical
  exact
    { toFun p := (p.1, if p.1 = 1 then p.2 + 1 else p.2)
      invFun p := (p.1, if p.1 = 1 then p.2 - 1 else p.2)
      left_inv := by rintro ⟨x,n⟩; by_cases h : x = 1 <;> simp [h]
      right_inv := by rintro ⟨x,n⟩; by_cases h : x = 1 <;> simp [h] }

private theorem diag_left {a b : G} (h : Commute a b) : Commute (diagonal a) (left b) := by
  apply Equiv.ext
  rintro ⟨x,n⟩
  change (a * (b * x) * a⁻¹, n) = (b * (a * x * a⁻¹), n)
  rw [← mul_assoc, h.eq]; simp only [mul_assoc]

private theorem diag_right (a b : G) : Commute (left a) (diagonal b * (left b)⁻¹) := by
  rw [← map_inv]
  apply Equiv.ext
  rintro ⟨x,n⟩
  change (a * (b * (b⁻¹ * x) * b⁻¹), n) = (b * (b⁻¹ * (a * x)) * b⁻¹, n)
  simp [mul_assoc]

private theorem lamp_diag (a : G) : Commute (lamp G) (diagonal a) := by
  classical
  apply Equiv.ext
  rintro ⟨x,n⟩
  have h : a * x * a⁻¹ = 1 ↔ x = 1 := by rw [mul_inv_eq_one, mul_eq_left]
  simp [lamp, diagonal, MulAut.conj_apply, h]

private theorem lamp_pow {a : G} (ha : a ≠ 1) (n : ℕ) :
    (bracket (lamp G) (left a) ^ n) (1,0) = (1, -(n : ℤ)) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, bracket, ← map_inv]
    simp [lamp, left, ha]
    omega

end Model

private noncomputable def action : Vertex X → Equiv.Perm (B W R × ℤ)
  | orig i => left (PresentedGroup.of i)
  | copy i => diagonal (PresentedGroup.of i)
  | mid => lamp _

private theorem action_incl (u : FreeGroup X) :
    FreeGroup.lift (action W R) (incl u) = left (PresentedGroup.mk (baseRels W R) u) := by
  have h : (FreeGroup.lift (action W R)).comp incl =
      left.comp (PresentedGroup.mk (baseRels W R)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [incl, action, PresentedGroup.of]
  exact DFunLike.congr_fun h u

private theorem valid (r) (hr : r ∈ pathRels W R) : FreeGroup.lift (action W R) r = 1 := by
  let q := PresentedGroup.mk (baseRels W R)
  have comm (i : X) : Commute (q (of i)) (q (W i)) := by
    rw [← bracket_eq_one, ← map_bracket]
    exact PresentedGroup.one_of_mem (.inl ⟨i, rfl⟩)
  have last : q R = 1 := PresentedGroup.one_of_mem (.inr rfl)
  rcases hr with ⟨i,rfl⟩ | ⟨i,j,_,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl <;>
    simp only [map_bracket, bracket_eq_one, map_mul, map_inv, FreeGroup.lift_apply_of,
      action_incl, action]
  · exact (diag_left (Commute.refl _)).symm
  · exact diag_right _ _
  · exact diag_left (comm i)
  · exact lamp_diag _
  · rw [show PresentedGroup.mk (baseRels W R) R = 1 from last, map_one]
    exact Commute.one_right _

/-- In the nontrivial case every positive power moves the point (1,0).
Only the existence of a homomorphism to permutations is required. -/
theorem detect_infinite {U : FreeGroup X} (hu : PresentedGroup.mk (baseRels W R) U ≠ 1) :
    ¬ IsOfFinOrder (detect W R U) := by
  let ρ := PresentedGroup.toGroup (valid W R)
  have him : ρ (detect W R U) =
      bracket (lamp (B W R)) (left (PresentedGroup.mk (baseRels W R) U)) := by
    rw [detect, map_bracket]
    exact congrArg (bracket (lamp (B W R))) (action_incl W R U)
  rintro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have hm := congrArg ρ he
  rw [map_pow, him, map_one] at hm
  have hp := lamp_pow hu n
  rw [hm, Equiv.Perm.one_apply, Prod.mk.injEq] at hp
  omega

/-- Peng, Lemma 5.2, allowing an arbitrary alphabet and arbitrary W, R. -/
theorem path_dichotomy (U : FreeGroup X) :
    (PresentedGroup.mk (baseRels W R) U = 1 ↔ detect W R U = 1) ∧
    (PresentedGroup.mk (baseRels W R) U ≠ 1 → ¬ IsOfFinOrder (detect W R U)) := by
  refine ⟨⟨detect_one W R, fun h => ?_⟩, detect_infinite W R⟩
  by_contra hne
  exact detect_infinite W R hne (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, by simp [h]⟩)

/-- The words in (5.1)–(5.2), with false = b and true = s. -/
def pathWords (N : ℕ) : Bool → FreeGroup Bool
  | false => bracket (of false) (of true) ^ N
  | true => of false * (bracket (of false) (of true))⁻¹

/-- Specialization to the five vertices of (5.2); the middle letter detects
the word problem of the two-generator, three-relator presentation (5.1). -/
theorem lemma_5_2 (N : ℕ) (r u : FreeGroup Bool) :
    (PresentedGroup.mk (baseRels (pathWords N) r) u = 1 ↔ detect (pathWords N) r u = 1) ∧
    (PresentedGroup.mk (baseRels (pathWords N) r) u ≠ 1 →
      ¬ IsOfFinOrder (detect (pathWords N) r u)) :=
  path_dichotomy (pathWords N) r u

end S4Undecidability.Path
