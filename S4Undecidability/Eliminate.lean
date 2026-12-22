module

public import S4Undecidability.Six
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Eliminating the six circle letters (Peng, Proposition 2.1)

Start with the free product of the six direct products ℤ × Hᵢ.
Killing the six surgery words yᵢ Bᵢ⁻¹ identifies yᵢ with Bᵢ.
The remaining restrictions are precisely the commutations of Bᵢ with Hᵢ.
The isomorphism below checks both directions and imposes no injection
hypotheses on the factors. This is the group calculation, not van Kampen.
-/

@[expose] public section

namespace S4Undecidability.Eliminate

open Six PathSystem Monoid

abbrev Factor (i : Idx) := PresentedGroup (factorRels i)
abbrev Piece (i : Idx) := Multiplicative ℤ × Factor i
abbrev Start := CoprodI Piece

def inc (i : Idx) : Piece i →* Start := CoprodI.of
def axis (i : Idx) : Multiplicative ℤ →* Start := (inc i).comp (MonoidHom.inl _ _)
def side (i : Idx) : Factor i →* Start := (inc i).comp (MonoidHom.inr _ _)
def circle (i : Idx) := axis i (Multiplicative.ofAdd 1)
def includeWord : FreeGroup Alphabet →* Start :=
  FreeGroup.lift fun p => side p.1 (PresentedGroup.of p.2)

theorem on_letter (i : Idx) (a : Lift.Letter) :
    includeWord (FreeGroup.of (i,a)) = side i (PresentedGroup.of a) :=
  FreeGroup.lift_apply_of

theorem on_factor (i : Idx) (w : FreeGroup Lift.Letter) :
    includeWord (FreeGroup.map (Prod.mk i) w) = side i (PresentedGroup.mk (factorRels i) w) := by
  have h : includeWord.comp (FreeGroup.map (Prod.mk i)) =
      (side i).comp (PresentedGroup.mk (factorRels i)) := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply, FreeGroup.map.of, on_letter]
    rfl
  exact DFunLike.congr_fun h w

theorem circle_commute (i : Idx) (g : Factor i) : Commute (circle i) (side i g) :=
  (MonoidHom.commute_inl_inr (Multiplicative.ofAdd (1 : ℤ)) g).map (inc i)

variable (R : FreeGroup Bool) (V : FreeGroup Vertex)

def surgeryWord (i : Idx) : Start := circle i * (includeWord (B R V i))⁻¹
abbrev killed := Subgroup.normalClosure (Set.range (surgeryWord R V))
abbrev Result := Start ⧸ killed R V
abbrev π := QuotientGroup.mk' (killed R V)

theorem substitute (i : Idx) : π R V (circle i) = π R V (includeWord (B R V i)) := by
  have h : π R V (surgeryWord R V i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  rwa [surgeryWord, map_mul, map_inv, mul_inv_eq_one] at h

def image : FreeGroup Alphabet →* Result R V := (π R V).comp includeWord

theorem valid : ∀ r ∈ rels R V, image R V r = 1 := by
  rintro _ (⟨i,r,hr,rfl⟩ | ⟨i,a,rfl⟩)
  · rw [image, MonoidHom.comp_apply, on_factor, PresentedGroup.one_of_mem hr, map_one, map_one]
  · rw [map_bracket, bracket_eq_one, image, MonoidHom.comp_apply, MonoidHom.comp_apply,
      on_letter, ← substitute]
    exact (circle_commute _ _).map (π R V)

def backward : G R V →* Result R V :=
  QuotientGroup.lift _ (image R V) (Subgroup.normalClosure_le_normal (fun _ hr => valid R V _ hr))

theorem backward_proj (u : FreeGroup Alphabet) :
    backward R V (proj R V u) = π R V (includeWord u) := rfl

/-- Assign the old circle to Bᵢ. This is a direct-product homomorphism
because the centralizer relations have been imposed. -/
def pieceMap (i : Idx) : Piece i →* G R V :=
  (zpowersHom _ (proj R V (B R V i))).noncommCoprod (factor R V i) fun n g =>
    (show Commute (factor R V i g) (proj R V (B R V i)) from
      central R V i _ ⟨g,rfl⟩).symm.zpow_left n.toAdd

def assemble : Start →* G R V := CoprodI.lift (pieceMap R V)

theorem assemble_side (i : Idx) (g : Factor i) :
    assemble R V (side i g) = factor R V i g := by
  change assemble R V (inc i (1,g)) = _
  rw [assemble, inc, CoprodI.lift_of]
  change proj R V (B R V i) ^ (0 : ℤ) * factor R V i g = _
  simp

theorem assemble_circle (i : Idx) :
    assemble R V (circle i) = proj R V (B R V i) := by
  change assemble R V (inc i (Multiplicative.ofAdd 1,1)) = _
  rw [assemble, inc, CoprodI.lift_of]
  change proj R V (B R V i) ^ (1 : ℤ) * factor R V i 1 = _
  rw [zpow_one, map_one, mul_one]

theorem assemble_word (u : FreeGroup Alphabet) :
    assemble R V (includeWord u) = proj R V u := by
  have h : (assemble R V).comp includeWord = proj R V := by
    apply FreeGroup.ext_hom
    rintro ⟨i,a⟩
    rw [MonoidHom.comp_apply, on_letter, assemble_side]
    exact factor_on R V i a
  exact DFunLike.congr_fun h u

def forward : Result R V →* G R V := by
  refine QuotientGroup.lift _ (assemble R V) (Subgroup.normalClosure_le_normal ?_)
  rintro _ ⟨i,rfl⟩
  change assemble R V (surgeryWord R V i) = 1
  rw [surgeryWord, map_mul, map_inv, assemble_circle, assemble_word,
    mul_inv_cancel]

theorem forward_π (u : Start) : forward R V (π R V u) = assemble R V u := rfl

theorem round_side (i : Idx) (g : Factor i) :
    backward R V (factor R V i g) = π R V (side i g) := by
  have h : (backward R V).comp (factor R V i) = (π R V).comp (side i) := by
    apply PresentedGroup.ext
    intro a
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      show factor R V i (PresentedGroup.of a) = _ from factor_on R V i a,
      backward_proj, on_letter]
  exact DFunLike.congr_fun h g

theorem round_start (u : Start) :
    backward R V (assemble R V u) = π R V u := by
  have h : (backward R V).comp (assemble R V) = π R V := by
    apply CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    rintro ⟨n,g⟩
    have e : inc i (n,g) = circle i ^ n.toAdd * side i g := by
      have hc : circle i ^ n.toAdd = axis i n := by
        rw [circle, ← map_zpow, ← ofAdd_zsmul]
        simp
      rw [hc]
      change inc i (n,g) = inc i (n,1) * inc i (1,g)
      rw [← map_mul]; simp
    change backward R V (assemble R V (inc i (n,g))) = π R V (inc i (n,g))
    rw [e, map_mul, map_zpow, assemble_circle, assemble_side, map_mul, map_zpow,
      backward_proj, round_side, map_mul, map_zpow, substitute]
  exact DFunLike.congr_fun h u

/-- The precise quotient after killing the surgery loops, with no residual
circle generators or unaccounted relations. -/
def equivalence : Result R V ≃* G R V where
  toFun := forward R V
  invFun := backward R V
  left_inv x := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (killed R V) x
    exact round_start R V u
  right_inv x := by
    obtain ⟨u,rfl⟩ := PresentedGroup.mk_surjective (rels R V) x
    exact assemble_word R V u
  map_mul' := map_mul _

end S4Undecidability.Eliminate
