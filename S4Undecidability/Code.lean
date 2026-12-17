module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Freeness of the direction codes (Peng, Lemma 6.1)

Instead of estimating cancellation, construct an action that reads a coded
word from right to left. A control state records the outer letter u, a vector
counting the v-run, and a position along the central run. The first central
step writes a free generator onto a separate output register. The remaining
steps return the control to its initial state. Since all steps are permutations
this handles inverses as well, with no bound on the positive run length.
-/

@[expose] public section

namespace S4Undecidability.Code

open FreeGroup (of)
open scoped Classical

variable {X : Type*}

/-- Letter number j+1 associated to the ordered pair (u,v). -/
@[ext] structure Symbol (X : Type*) where
  u : X
  v : X
  ne : u ≠ v
  j : ℕ

def word (c : Symbol X) : FreeGroup X :=
  of c.u * of c.v ^ (c.j + 1) * of c.u ^ 40 * of c.v ^ (c.j + 1) * of c.u

def encode : FreeGroup (Symbol X) →* FreeGroup X := FreeGroup.lift word

noncomputable section

private abbrev Tape (X : Type*) := X → ℤ
private abbrev Control (X : Type*) := Option (X × Tape X × ℤ)
private abbrev Register (X : Type*) := FreeGroup (Symbol X)

private def mark (v : X) (n : ℕ) : Tape X := fun x => if x = v then n else 0

private theorem mark_zero (v : X) : mark v 0 = 0 := by
  funext x; simp [mark]

private theorem mark_succ (v : X) (n : ℕ) : mark v (n+1) = mark v n + mark v 1 := by
  funext x; by_cases h : x = v <;> simp [mark, h]

private theorem mark_ne (v : X) (n : ℕ) : mark v (n+1) ≠ 0 := by
  intro he
  have h := congrFun he v
  simp [mark] at h
  omega

private def key (c : Symbol X) := (c.u, mark c.v (c.j+1))

private theorem key_injective : Function.Injective (key (X := X)) := by
  intro c d h
  obtain ⟨hu, hm⟩ := Prod.mk.inj h
  have hv : c.v = d.v := by
    by_contra hne
    have h := congrFun hm c.v
    simp [mark, hne] at h
    omega
  have hj : c.j = d.j := by
    have h := congrFun hm d.v
    simp [mark, hv] at h
    omega
  exact Symbol.ext hu hv hj

/-- Away from the outer letter we alter the tape; at the outer letter we
advance the central counter. On an empty tape 40 is sent back to 0. -/
private def step (a : X) : Equiv.Perm (X × Tape X × ℤ) where
  toFun
    | (u,t,i) => if u = a then (u,t,if t = 0 then i - 40 else i + 1)
      else (u,if i = 0 then t + mark a 1 else t - mark a 1,i)
  invFun
    | (u,t,i) => if u = a then (u,t,if t = 0 then i + 40 else i - 1)
      else (u,if i = 0 then t - mark a 1 else t + mark a 1,i)
  left_inv := by
    rintro ⟨u,t,i⟩
    by_cases h : u = a
    · by_cases ht : t = 0 <;> simp [h, ht]
    · by_cases hi : i = 0 <;> simp [h, hi]
  right_inv := by
    rintro ⟨u,t,i⟩
    by_cases h : u = a
    · by_cases ht : t = 0 <;> simp [h, ht]
    · by_cases hi : i = 0 <;> simp [h, hi]

private def move (a : X) : Equiv.Perm (Control X) :=
  (Equiv.optionCongr (step a)).trans (Equiv.swap none (some (a,0,0)))

private def emit (a : X) : Control X → Register X
  | none => 1
  | some (u,t,i) =>
    if u = a ∧ i = 0 then Function.extend key of (fun _ => 1) (u,t) else 1

private def act (a : X) : Equiv.Perm (Control X × Register X) where
  toFun p := (move a p.1, emit a p.1 * p.2)
  invFun p := ((move a).symm p.1, (emit a ((move a).symm p.1))⁻¹ * p.2)
  left_inv := by rintro ⟨s,r⟩; simp
  right_inv := by rintro ⟨s,r⟩; simp

private theorem start (a : X) (r : Register X) :
    act a (none,r) = (some (a,0,0),r) := by
  simp [act, move, emit]

private theorem finish (a : X) (r : Register X) :
    act a (some (a,0,40),r) = (none,r) := by
  simp [act, move, step, emit]

private theorem outward {u v : X} (h : u ≠ v) (r : Register X) (n : ℕ) :
    (act v ^ n) (some (u,0,0),r) = (some (u,mark v n,0),r) := by
  induction n with
  | zero => simp [mark_zero]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, mark_succ]
    simp [act, move, step, emit, h, Equiv.swap_apply_def]

private theorem inward {u v : X} (h : u ≠ v) (r : Register X) (n : ℕ) :
    (act v ^ n) (some (u,mark v n,40),r) = (some (u,0,40),r) := by
  induction n with
  | zero => simp [mark_zero]
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, mark_succ]
    have step' : act v (some (u,mark v n + mark v 1,40),r) = (some (u,mark v n,40),r) := by
      simp [act, move, step, emit, h, Equiv.swap_apply_def]
    rw [step', ih]

private theorem middle (c : Symbol X) (r : Register X) (n : ℕ) :
    (act c.u ^ (n+1)) (some (c.u,mark c.v (c.j+1),0),r) =
      (some (c.u,mark c.v (c.j+1),(n : ℤ)+1), of c * r) := by
  have read : Function.extend key of (fun _ => 1) (c.u,mark c.v (c.j+1)) = of c :=
    key_injective.extend_apply of (fun _ => 1) c
  induction n with
  | zero => simp [act, move, step, emit, mark_ne, Equiv.swap_apply_def, read]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [act, move, step, emit, mark_ne, Equiv.swap_apply_def, hn]

private theorem read_word (c : Symbol X) (r : Register X) :
    FreeGroup.lift act (word c) (none,r) = (none, of c * r) := by
  simp only [word, map_mul, map_pow, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]
  rw [start, outward c.ne, middle c r 39]
  change act c.u ((act c.v ^ (c.j + 1)) (some (c.u,mark c.v (c.j+1),40),of c * r)) = _
  rw [inward c.ne, finish]

private theorem read_all (w : FreeGroup (Symbol X)) (r : Register X) :
    FreeGroup.lift act (encode w) (none,r) = (none,w * r) := by
  induction w generalizing r with
  | one => simp
  | of c => rw [encode, FreeGroup.lift_apply_of, read_word]
  | inv_of c ih =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq]
    simp [ih]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]

/-- Peng, Lemma 6.1, for any alphabet and every positive j (not just 1,…,8). -/
theorem encode_injective : Function.Injective (encode (X := X)) := by
  intro a b h
  have hr := read_all a 1
  rw [h, read_all] at hr
  simpa using hr.symm

/-- Read arbitrary values on the code basis, only on the subgroup it generates. -/
def decode {G : Type*} [Group G] (f : Symbol X → G) : (encode (X := X)).range →* G :=
  (FreeGroup.lift f).comp (MonoidHom.ofInjective encode_injective).symm.toMonoidHom

@[simp] theorem decode_apply {G : Type*} [Group G] (f : Symbol X → G) (w : FreeGroup (Symbol X)) :
    decode f (encode.rangeRestrict w) = FreeGroup.lift f w := by
  change FreeGroup.lift f ((MonoidHom.ofInjective encode_injective).symm
    (MonoidHom.ofInjective encode_injective w)) = _
  rw [MulEquiv.symm_apply_apply]

end

end S4Undecidability.Code
