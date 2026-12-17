module

public import S4Undecidability.Path
public import S4Undecidability.Factors

/-!
# The actual three-relator group of Peng, §§5 and 7

Use the two-letter alphabet of `Path` (false = b, true = s), and write
the third relator and word comparison in the free group before passing to
the presentation. The model criterion of Lemma 7.2 only needs to check
the three relators, not postulate a map out of the quotient.
-/

@[expose] public section

namespace S4Undecidability.Three

open Slices
open Factors (L project Z)
open FreeGroup (of)

section Naturality

variable {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G)

theorem map_letter (u : Primary) (i : Slice) :
    f (Affine.letter x y u i) = Affine.letter (f x) (f y) u i := by
  unfold Affine.letter Affine.act
  rw [MulAut.conj_symm_apply, MulAut.conj_symm_apply]
  simp only [Affine.A, Affine.T, map_mul, map_pow, map_inv, map_bracket]

theorem map_eval (i : Slice) (w : FreeGroup Primary) :
    f (Affine.eval x y i w) = Affine.eval (f x) (f y) i w := by
  have eq : f.comp (Affine.eval x y i) = Affine.eval (f x) (f y) i := by
    apply FreeGroup.ext_hom
    intro u
    simp only [Affine.eval, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_letter]
  exact DFunLike.congr_fun eq w

theorem map_relator (w : FreeGroup Primary) :
    f (Affine.relator x y w) = Affine.relator (f x) (f y) w := by
  simp only [Affine.relator, Affine.delta, map_bracket, map_mul, map_inv, map_eval, map_letter]

end Naturality

/-- The third relator (7.3) on the original generators. -/
def R (W : FreeGroup Primary) : FreeGroup Bool := Affine.relator (of false) (of true) W

/-- The literal comparison word in (7.3), independent of the quotient. -/
def U (w : FreeGroup Primary) : FreeGroup Bool :=
  Affine.eval (of false) (of true) 0 w * (Affine.eval (of false) (of true) 1 w)⁻¹

variable (W : FreeGroup Primary)

abbrev rels := Path.baseRels (Path.pathWords 160205) (R W)

abbrev B := Path.B (Path.pathWords 160205) (R W)

def b : B W := PresentedGroup.of false

def s : B W := PresentedGroup.of true

/-- The two commutators encoded in the path presentation give B*'s relations. -/
theorem relations : Affine.Relations (b W) (s W) := by
  have hc (i : Bool) : Commute (PresentedGroup.mk (rels W) (of i))
      (PresentedGroup.mk (rels W) (Path.pathWords 160205 i)) := by
    rw [← bracket_eq_one, ← map_bracket]
    exact PresentedGroup.one_of_mem (.inl ⟨i, rfl⟩)
  constructor
  · simpa only [Path.pathWords, map_mul, map_inv, map_bracket, Affine.A, Affine.T,
      b, s, PresentedGroup.of] using hc true
  · simpa only [Path.pathWords, map_pow, map_bracket, Affine.T, b, s, PresentedGroup.of]
      using hc false

theorem relator : Affine.relator (b W) (s W) W = 1 := by
  have h : PresentedGroup.mk (rels W) (R W) = 1 := PresentedGroup.one_of_mem (.inr rfl)
  rw [R, map_relator] at h
  exact h

/-- The substitutions from the entire direct product, now in B itself. -/
def subst (i : Slice) : L →* B W :=
  Factors.subst (b W) (s W) (relations W) (relator W) i

@[simp] theorem subst_project (i : Slice) (w : FreeGroup Primary) :
    subst W i (project w) = Affine.eval (b W) (s W) i w :=
  Factors.subst_project _ _ _ _ i w

/-- The agreement assertion of Lemma 7.1 inside the concrete presentation. -/
theorem agree (i j : Slice) (z : L) (hz : z ∈ Z W) : subst W i z = subst W j z :=
  Factors.agree _ _ _ _ i j z hz

theorem mk_U (w : FreeGroup Primary) :
    PresentedGroup.mk (rels W) (U w) = subst W 0 (project w) * (subst W 1 (project w))⁻¹ := by
  rw [U, map_mul, map_inv, map_eval, map_eval, subst_project, subst_project]
  rfl

section Model

variable {G : Type*} [Group G] (b' s' : G)
  (h : Affine.Relations b' s') (hR : Affine.relator b' s' W = 1)

def generators : Bool → G
  | false => b'
  | true => s'

private theorem validPair (n : ℕ) (hf : Commute s' (Affine.A b' s'))
    (hp : Commute b' (Affine.T b' s' ^ n)) (i : Bool) :
    FreeGroup.lift (generators b' s') (bracket (of i) (Path.pathWords n i)) = 1 := by
  cases i
  · simpa only [map_bracket, map_pow, Path.pathWords, FreeGroup.lift_apply_of,
      generators, bracket_eq_one, Affine.T] using hp
  · simpa only [map_bracket, map_mul, map_inv, Path.pathWords, FreeGroup.lift_apply_of,
      generators, bracket_eq_one, Affine.A, Affine.T] using hf

include h hR in
theorem valid : ∀ r ∈ rels W, FreeGroup.lift (generators b' s') r = 1 := by
  rintro r (⟨i,rfl⟩ | rfl)
  · exact validPair b' s' 160205 h.fixed h.periodic i
  · rw [R, map_relator, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact hR

/-- Realize the presentation in any group satisfying the three relations. -/
def lift : B W →* G := PresentedGroup.toGroup (valid W b' s' h hR)

@[simp] theorem lift_b : lift W b' s' h hR (b W) = b' := by
  rw [lift, b, PresentedGroup.toGroup.of]
  rfl

@[simp] theorem lift_s : lift W b' s' h hR (s W) = s' := by
  rw [lift, s, PresentedGroup.toGroup.of]
  rfl

theorem lift_subst_project (i : Slice) (w : FreeGroup Primary) :
    lift W b' s' h hR (subst W i (project w)) = Affine.eval b' s' i w := by
  rw [subst_project, map_eval, lift_b, lift_s]

end Model

end S4Undecidability.Three
