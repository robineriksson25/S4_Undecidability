module

public import S4Undecidability.PathSystem
public import S4Undecidability.Lift

/-! # The explicit six-factor group of Peng §8

These are group presentations, not triangulations. In particular the yes
case below does not need to assume that any of the factors embeds, or even
that the projective lifts of §3 have been constructed.
-/

@[expose] public section

namespace S4Undecidability.Six

open PathSystem Subgroup
open FreeGroup (of)
open Lift (Letter slope gen)
open Path.Vertex

abbrev Idx := Option Vertex
abbrev Alphabet := Idx × Letter

def q : Idx → ℕ
  | none => 7
  | some (orig false) => 11
  | some (orig true) => 13
  | some (copy false) => 17
  | some (copy true) => 19
  | some mid => 23

theorem primes (i : Idx) : (q i).Prime ∧ 7 ≤ q i := by
  cases i with
  | none => decide
  | some v =>
    cases v with
    | orig j | copy j => cases j <;> decide
    | mid => decide

theorem coprime (i j : Vertex) (h : i ≠ j) : (q (some i)).Coprime (q (some j)) := by
  have inj : Function.Injective (fun v : Vertex => q (some v)) := by
    let back : ℕ → Vertex
      | 11 => orig false
      | 13 => orig true
      | 17 => copy false
      | 19 => copy true
      | _ => mid
    have inv : Function.LeftInverse back (fun v : Vertex => q (some v)) := by
      rintro (b | b | _)
      · cases b <;> rfl
      · cases b <;> rfl
      · rfl
    exact inv.injective
  exact (Nat.coprime_primes (primes _).1 (primes _).1).mpr (fun he => h (inj he))

def H (v : Vertex) : FreeGroup Alphabet := of (some v, .h)
def K (v : Vertex) : FreeGroup Alphabet := of (some v, .k)
def T : FreeGroup Alphabet := of (none, .h)

/-- The ordered product of five commutators, before quotienting. -/
def productOn (R : FreeGroup Bool) (vs : List Vertex) : FreeGroup Alphabet :=
  (vs.map fun i => bracket (K i)
    (((later i).map K).prod * FreeGroup.lift H (label R i))).prod

def product (R : FreeGroup Bool) := productOn R vertices

variable (R : FreeGroup Bool) (V : FreeGroup Vertex)

/-- B₀ = V P t⁻¹; the other five words do not depend on V. -/
def B : Idx → FreeGroup Alphabet
  | none => FreeGroup.lift H V * product R * T⁻¹
  | some i => T * (H i)⁻¹

abbrev factorRels (i : Idx) := Lift.relators (q i) (slope (q i))

/-- Quotient of the free product by the six centralization requirements.
It suffices to impose each on four letters. -/
def rels : Set (FreeGroup Alphabet) :=
  {w | (∃ i, ∃ r ∈ factorRels i, w = FreeGroup.map (Prod.mk i) r) ∨
       (∃ i x, w = bracket (B R V i) (of (i,x)))}

abbrev G := PresentedGroup (rels R V)
abbrev proj := PresentedGroup.mk (rels R V)

def factor (i : Idx) : PresentedGroup (factorRels i) →* G R V :=
  PresentedGroup.map (FreeGroup.map (Prod.mk i)) (fun r hr => .inl ⟨i,r,hr,rfl⟩)

theorem factor_on (i : Idx) (x : Letter) :
    factor R V i (gen (q i) (slope (q i)) x) = proj R V (of (i,x)) := by
  change proj R V (FreeGroup.map (Prod.mk i) (of x)) = _
  rw [FreeGroup.map.of]

theorem central (i : Idx) : proj R V (B R V i) ∈ centralizer (factor R V i).range := by
  rintro _ ⟨x,rfl⟩
  change Commute (factor R V i x) (proj R V (B R V i))
  -- Work in the inverse image so that generation applies inside the factor.
  rw [← mem_centralizer_singleton_iff, ← mem_comap]
  apply PresentedGroup.generated_by
  intro a
  rw [mem_comap, mem_centralizer_singleton_iff]
  apply Commute.symm
  rw [show factor R V i (PresentedGroup.of a) = _ from factor_on R V i a,
    ← bracket_eq_one, ← map_bracket]
  exact PresentedGroup.one_of_mem (.inr ⟨i,a,rfl⟩)

theorem generated (i : Idx) :
    (factor R V i).range ≤ closure (Set.range fun a : ℤ =>
      (proj R V (of (i,.h)) ^ a)⁻¹ * proj R V (of (i,.k)) *
        (proj R V (of (i,.h)) ^ a) * (proj R V (of (i,.k)))⁻¹) := by
  have Y := Lift.filling (Lift.slope_sign (primes i).1 (primes i).2)
  exact le_of_eq (by simpa only [factor_on] using Y.image_generated (factor R V i))

/-- The five positive factors meet all the input conditions of Lemma 4.2. -/
def system : Graph.System Vertex (G R V) where
  H i := (factor R V (some i)).range
  h i := proj R V (H i)
  k i := proj R V (K i)
  t := proj R V T
  q i := q (some i)
  h_mem i := ⟨_, factor_on R V (some i) .h⟩
  k_mem i := ⟨_, factor_on R V (some i) .k⟩
  nonzero i := (primes _).1.ne_zero
  coprime := coprime
  periodic := by
    intro i
    rintro _ ⟨x,rfl⟩
    have Y := Lift.filling (Lift.slope_sign (primes (some i)).1 (primes (some i)).2)
    have c := ((Y.period x).symm.map (factor R V (some i))).eq
    rw [map_pow, factor_on] at c
    exact c
  generators i := generated R V (some i)
  surgery i := by
    have e := central R V (some i)
    rw [B, map_mul, map_inv] at e
    exact e

theorem map_vertices (w : FreeGroup Vertex) :
    proj R V (FreeGroup.lift H w) = FreeGroup.lift (system R V).h w := by
  have he : (proj R V).comp (FreeGroup.lift H) = FreeGroup.lift (system R V).h := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he w

theorem map_product : proj R V (product R) = P (system R V) R := by
  unfold product productOn P Graph.System.product Graph.System.word
  rw [← List.prod_map_hom]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, map_bracket, map_mul, ← List.prod_map_hom, map_vertices]
  rfl

def realizes : Realizes (system R V) R V where
  H₀ := (factor R V none).range
  k₀ := proj R V (of (none,.k))
  k_mem := ⟨_, factor_on R V none .k⟩
  t_mem := ⟨_, factor_on R V none .h⟩
  differences := generated R V none
  generate := by
    apply top_unique
    intro x _
    apply PresentedGroup.generated_by
    rintro ⟨i,a⟩
    cases i with
    | none => exact le_sup_left (a := (factor R V none).range) ⟨_, factor_on R V none a⟩
    | some j =>
      have e : (factor R V (some j)).range ≤ ⨆ i, (system R V).H i :=
        le_iSup (system R V).H j
      exact (e.trans le_sup_right) ⟨_, factor_on R V (some j) a⟩
  surgery := by
    have e := central R V none
    rw [B, map_mul, map_mul, map_inv, map_vertices, map_product] at e
    exact e

/-- A map K → G(V), obtained without assuming K embeds. -/
def fromPath := (realizes R V).η

/-- Concrete algebraic yes branch: the six-factor presentation collapses
whenever the original input is trivial. -/
theorem collapse {X : Type} {d : Set (FreeGroup X)} (tab : Placement.Table d)
    (num : Option X ↪ ℕ) (w : FreeGroup X) (hw : PresentedGroup.mk d w = 1) :
    ∀ x : G (Three.R (Orbit.W tab num)) (Reduction.V num w), x = 1 :=
  collapse_of_word _ tab num w (realizes _ _) hw

end S4Undecidability.Six
