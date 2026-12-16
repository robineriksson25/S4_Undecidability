module

public import Mathlib.GroupTheory.PushoutI

/-!
## Exact intersections in the model for Peng, §7.3

The paper uses five copies of a group `L`, each attached along the very same
subgroup `Z`.  We allow any index type.  Mathlib's normal-form theorem for
wide pushouts deals with all the copies at once.

The transfer to a target group `B` is conditional: one must still construct
the maps from the presentation and prove agreement on `Z` (Lemma 7.1).
-/

public section

namespace S4Undecidability.Intersection

open Monoid

variable {L : Type*} [Group L]

/-- The amalgam of copies of `L` along the inclusions of `Z`. -/
abbrev Amalgam (ι : Type*) (Z : Subgroup L) :=
  PushoutI (G := fun _ : ι => L) (fun _ => Z.subtype)

variable {ι : Type*} (Z : Subgroup L)

/-- The inclusion of one slice into the amalgam. -/
abbrev slice (i : ι) : L →* Amalgam ι Z :=
  PushoutI.of (G := fun _ : ι => L) (φ := fun _ => Z.subtype) i

theorem slice_injective (i : ι) : Function.Injective (slice Z i) :=
  PushoutI.of_injective (G := fun _ : ι => L) (φ := fun _ => Z.subtype)
    (fun _ => Z.subtype_injective) i

/-- Equality of two elements from distinct slices detects the common subgroup,
including the fact that both elements arise from the *same* element of `Z`. -/
theorem slice_eq_iff {i j : ι} (hij : i ≠ j) (x y : L) :
    slice Z i x = slice Z j y ↔ x = y ∧ x ∈ Z := by
  have hbase (k : ι) (z : Z) :
      slice Z k z = PushoutI.base (G := fun _ : ι => L) (fun _ => Z.subtype) z :=
    PushoutI.of_apply_eq_base (G := fun _ : ι => L) (fun _ => Z.subtype) k z
  constructor
  · intro h
    have hmem : slice Z i x ∈ (slice Z i).range ⊓ (slice Z j).range :=
      ⟨⟨x, rfl⟩, ⟨y, h.symm⟩⟩
    have hrange := PushoutI.inf_of_range_eq_base_range
      (G := fun _ : ι => L) (φ := fun _ => Z.subtype) (fun _ => Z.subtype_injective) hij
    rw [hrange] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hx : (z : L) = x := slice_injective Z i ((hbase i z).trans hz)
    have hy : (z : L) = y := slice_injective Z j ((hbase j z).trans (hz.trans h))
    exact ⟨hx.symm.trans hy, hx ▸ z.property⟩
  · rintro ⟨rfl, hx⟩
    exact (hbase i ⟨x, hx⟩).trans (hbase j ⟨x, hx⟩).symm

section Relabel

variable (α : L ≃* L) (hα : ∀ x, α x ∈ Z ↔ x ∈ Z) (σ : Equiv.Perm ι)

/-- Apply one common automorphism on all factors and permute the slices.
The homomorphisms agree on the base because their restrictions all use `α`. -/
def relabelHom : Amalgam ι Z →* Amalgam ι Z :=
  PushoutI.lift (G := fun _ : ι => L) (φ := fun _ => Z.subtype)
    (fun i => (slice Z (σ i)).comp α.toMonoidHom)
    ((PushoutI.base (G := fun _ : ι => L) (fun _ => Z.subtype)).comp
      ((α.toMonoidHom.comp Z.subtype).codRestrict Z (fun z => (hα z).mpr z.property)))
    (by
      intro i
      apply MonoidHom.ext
      intro z
      exact PushoutI.of_apply_eq_base (G := fun _ : ι => L) (fun _ => Z.subtype)
        (σ i) ⟨α z, (hα z).mpr z.property⟩)

@[simp] theorem relabelHom_slice (i : ι) (x : L) :
    relabelHom Z α hα σ (slice Z i x) = slice Z (σ i) (α x) := by
  simp only [relabelHom, slice, PushoutI.lift_of, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]

variable [Nonempty ι]

private theorem relabelHom_leftInverse (hinv : ∀ x, α.symm x ∈ Z ↔ x ∈ Z) :
    Function.LeftInverse (relabelHom Z α.symm hinv σ.symm) (relabelHom Z α hα σ) := by
  have h : (relabelHom Z α.symm hinv σ.symm).comp (relabelHom Z α hα σ) =
      MonoidHom.id (Amalgam ι Z) := by
    apply PushoutI.hom_ext_nonempty
    intro i
    apply MonoidHom.ext
    intro x
    change relabelHom Z α.symm hinv σ.symm (relabelHom Z α hα σ (slice Z i x)) =
      slice Z i x
    simp
  exact fun x => DFunLike.congr_fun h x

/-- In §7.3, `α` is induced by a primary affine map preserving the orbit
subgroup `Z`, and `σ` is the accompanying permutation of the five slices. -/
def relabel : Amalgam ι Z ≃* Amalgam ι Z :=
  let hinv : ∀ x, α.symm x ∈ Z ↔ x ∈ Z := fun x => by
    simpa using (hα (α.symm x)).symm
  { toFun := relabelHom Z α hα σ
    invFun := relabelHom Z α.symm hinv σ.symm
    left_inv := relabelHom_leftInverse Z α hα σ hinv
    right_inv := relabelHom_leftInverse Z α.symm hinv σ.symm hα
    map_mul' := map_mul _ }

@[simp] theorem relabel_slice (i : ι) (x : L) :
    relabel Z α hα σ (slice Z i x) = slice Z (σ i) (α x) :=
  relabelHom_slice Z α hα σ i x

/-- Composition in order of application, as for the paper's right action. -/
theorem relabel_trans (β : L ≃* L) (hβ : ∀ x, β x ∈ Z ↔ x ∈ Z) (τ : Equiv.Perm ι) :
    (relabel Z α hα σ).trans (relabel Z β hβ τ) =
      relabel Z (α.trans β) (fun x => (hβ (α x)).trans (hα x)) (σ.trans τ) := by
  apply MulEquiv.toMonoidHom_injective
  apply PushoutI.hom_ext_nonempty
  intro i
  apply MonoidHom.ext
  intro x
  exact ((congrArg (relabel Z β hβ τ) (relabel_slice Z α hα σ i x)).trans
    (relabel_slice Z β hβ τ (σ i) (α x))).trans
      (relabel_slice Z (α.trans β) (fun t => (hβ (α t)).trans (hα t)) (σ.trans τ) i x).symm

@[simp] theorem relabel_refl :
    relabel Z (MulEquiv.refl L) (fun _ => Iff.rfl) (Equiv.refl ι) =
      MulEquiv.refl (Amalgam ι Z) := by
  apply MulEquiv.toMonoidHom_injective
  apply PushoutI.hom_ext_nonempty
  intro i
  apply MonoidHom.ext
  intro x
  exact relabel_slice Z (MulEquiv.refl L) (fun _ => Iff.rfl) (Equiv.refl ι) i x

end Relabel

variable {B M : Type*} [Group B] [Group M]
  (f : ι → L →* B) (ρ : B →* M) (embed : Amalgam ι Z →* M)
  (hinj : Function.Injective embed)
  (hmodel : ∀ i x, ρ (f i x) = embed (slice Z i x))

include hinj hmodel

/-- The model detects injectivity of each substitution, without assuming
that the homomorphism from `B` to the model is injective. -/
theorem substitution_injective (i : ι) : Function.Injective (f i) := by
  intro x y h
  apply slice_injective Z i
  apply hinj
  rw [← hmodel, ← hmodel, h]

/-- The transfer step of Lemma 7.2. In the paper `M` is a semidirect product
and `embed` is its left-factor inclusion. -/
theorem substitution_eq_iff
    (agree : ∀ i j, ∀ z ∈ Z, f i z = f j z) {i j : ι} (hij : i ≠ j) (x y : L) :
    f i x = f j y ↔ x = y ∧ x ∈ Z := by
  constructor
  · intro h
    apply (slice_eq_iff Z hij x y).mp
    apply hinj
    rw [← hmodel, ← hmodel, h]
  · rintro ⟨rfl, hx⟩
    exact agree i j x hx

/-- The word comparison used in Proposition 5.1, for any two distinct slices. -/
theorem comparison_eq_one_iff
    (agree : ∀ i j, ∀ z ∈ Z, f i z = f j z) {i j : ι} (hij : i ≠ j) (x : L) :
    f i x * (f j x)⁻¹ = 1 ↔ x ∈ Z := by
  rw [mul_inv_eq_one, substitution_eq_iff Z f ρ embed hinj hmodel agree hij, and_iff_right rfl]

end S4Undecidability.Intersection
