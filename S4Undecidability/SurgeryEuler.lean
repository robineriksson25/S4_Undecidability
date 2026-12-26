module

public import S4Undecidability.CircleEuler
public import S4Undecidability.SphereEuler
public import OAI.AlgebraicTopology.AugmentedSingular.EulerOpenCover

/-!
# The Euler characteristic of simultaneous circle surgery (Peng §2)

The exterior's Euler characteristic is *derived* from the open cover before
surgery. In particular no finite CW model for the exterior is required.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SurgeryEuler

open OAI.AlgebraicTopology VanKampen AugmentedSingular Set
open scoped Function

variable {I X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a b e : ℤ}

private def restrict {A B : Set X} (h : A ⊆ B) :
    A ≃ₜ ↥((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  invFun y := ⟨y.val.val,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem disjoint_union {A B : Set X} (oa : IsOpen A) (ob : IsOpen B) (d : Disjoint A B)
    (ha : HasEulerCharacteristic ℚ A a) (hb : HasEulerCharacteristic ℚ B b) :
    HasEulerCharacteristic ℚ ↥(A ∪ B) (a+b) := by
  let U := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A
  let V := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B
  have c : univ ⊆ interior U ∪ interior V := by
    rw [(oa.preimage continuous_subtypeVal).interior_eq, (ob.preimage continuous_subtypeVal).interior_eq]
    exact fun x _ => x.property
  have : IsEmpty ↥(U ∩ V) := ⟨fun x => disjoint_left.mp d x.property.1 x.property.2⟩
  have u := ha.homeomorph (restrict (subset_union_left (t := B)))
  have v := hb.homeomorph (restrict (subset_union_right (s := A)))
  simpa only [sub_zero] using HasEulerCharacteristic.open_cover c u v
    (HasEulerCharacteristic.empty (k := ℚ) (X := ↥(U ∩ V)))

theorem family [Finite I] (V : I → Set X) (o : ∀ i, IsOpen (V i))
    (d : Pairwise (Disjoint on V)) (h : ∀ i, HasEulerCharacteristic ℚ (V i) b) :
    HasEulerCharacteristic ℚ ↥(⋃ i, V i) (b * Nat.card I) := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : HasEulerCharacteristic ℚ ↥(⋃ i ∈ s, V i) (b * s.card) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⋃ i ∈ (∅ : Finset I), V i) = ∅ by ext; simp,
        Finset.card_empty, Nat.cast_zero, mul_zero]
      exact HasEulerCharacteristic.empty
    | @insert i t hi ih =>
      have hd : Disjoint (V i) (⋃ j ∈ t, V j) := by
        apply disjoint_left.mpr
        intro x hx hy
        obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hy
        exact disjoint_left.mp (d (show i ≠ j by rintro rfl; contradiction)) hx hy
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one, mul_add, mul_one, add_comm]
      exact disjoint_union (o i) (isOpen_biUnion fun j _ => o j) hd (h i) ih
  have eq : (⋃ i ∈ (Finset.univ : Finset I), V i) = ⋃ i, V i := by ext; simp
  have hh := aux Finset.univ
  rw [eq, Finset.card_univ, ← Nat.card_eq_fintype_card] at hh
  exact hh

variable [Finite I] (P : StarCover I Unit X)

omit [Finite I] in
theorem cover : univ ⊆ interior P.U ∪ interior (⋃ i, P.V i) := by
  rw [P.openU.interior_eq, (isOpen_iUnion P.openV).interior_eq]
  exact fun x _ => (P.cover x).imp_right mem_iUnion.mpr

theorem intersections (h : ∀ i, HasEulerCharacteristic ℚ (P.E i P.preferred) 0) :
    HasEulerCharacteristic ℚ ↥(P.U ∩ ⋃ i, P.V i) 0 := by
  have eq : P.U ∩ ⋃ i, P.V i = ⋃ i, P.E i P.preferred := by
    ext x
    constructor
    · rintro ⟨u,v⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp v
      obtain ⟨j,hj⟩ := P.common u hi
      exact mem_iUnion.mpr ⟨i,hj⟩
    · intro h'
      obtain ⟨i,hi⟩ := mem_iUnion.mp h'
      exact ⟨P.overlap_subset_left i _ hi, mem_iUnion.mpr ⟨i,P.overlap_subset_right i _ hi⟩⟩
  have pair : Pairwise (Disjoint on fun i => P.E i P.preferred) :=
    fun i j ne => (P.disjoint_sides ne).mono (P.overlap_subset_right i _) (P.overlap_subset_right j _)
  rw [eq]
  simpa only [zero_mul] using family _ (fun i => P.openE i P.preferred) pair h

theorem exterior (tubes : ∀ i, HasEulerCharacteristic ℚ (P.V i) b)
    (collars : ∀ i, HasEulerCharacteristic ℚ (P.E i P.preferred) 0)
    (h : HasEulerCharacteristic ℚ X e) : HasEulerCharacteristic ℚ P.U (e - b * Nat.card I) := by
  simpa only [add_zero] using HasEulerCharacteristic.left_of_cover (cover P)
    (family P.V P.openV P.disjoint_sides tubes) (intersections P collars) h

theorem filled (tubes : ∀ i, HasEulerCharacteristic ℚ (P.V i) b)
    (collars : ∀ i, HasEulerCharacteristic ℚ (P.E i P.preferred) 0)
    (h : HasEulerCharacteristic ℚ P.U e) : HasEulerCharacteristic ℚ X (e + b * Nat.card I) := by
  simpa only [sub_zero] using HasEulerCharacteristic.open_cover (cover P) h
    (family P.V P.openV P.disjoint_sides tubes) (intersections P collars)

theorem oldEuler : HasEulerCharacteristic ℚ Collar.Old 0 := by
  let := Collar.ball_contractible 3
  exact CircleEuler.product (X := Collar.Ball 3) HasEulerCharacteristic.contractible

theorem overlapEuler : HasEulerCharacteristic ℚ Collar.Overlap 0 :=
  CircleEuler.product SphereEuler.band

/-- Only a homeomorphism of the two open exteriors is needed. No choice of
framing, orientation or parameterization of the overlap affects this result. -/
theorem surgery (before : StarCover I Unit Y) (after : StarCover I Unit X)
    (old : ∀ i, before.V i ≃ₜ Collar.Old) (new : ∀ i, after.V i ≃ₜ Collar.New)
    (eo : ∀ i, before.E i before.preferred ≃ₜ Collar.Overlap)
    (en : ∀ i, after.E i after.preferred ≃ₜ Collar.Overlap)
    (outside : before.U ≃ₜ after.U) (h : HasEulerCharacteristic ℚ Y e) :
    HasEulerCharacteristic ℚ X (e + 2 * Nat.card I) := by
  have ex := exterior before (fun i => oldEuler.homeomorph (old i).symm)
    (fun i => overlapEuler.homeomorph (eo i).symm) h
  rw [zero_mul, sub_zero] at ex
  exact filled after (fun i => SphereEuler.new.homeomorph (new i).symm)
    (fun i => overlapEuler.homeomorph (en i).symm) (ex.homeomorph outside)

theorem single (before : StarCover Unit Unit Y) (after : StarCover Unit Unit X)
    (old : before.V () ≃ₜ Collar.Old) (new : after.V () ≃ₜ Collar.New)
    (eo : before.E () before.preferred ≃ₜ Collar.Overlap)
    (en : after.E () after.preferred ≃ₜ Collar.Overlap)
    (outside : before.U ≃ₜ after.U) (h : HasEulerCharacteristic ℚ Y e) :
    HasEulerCharacteristic ℚ X (e + 2) := by
  simpa using surgery before after (fun _ => old) (fun _ => new)
    (fun _ => eo) (fun _ => en) outside h

theorem six_indices : Nat.card Six.Idx = 6 := by
  rw [← Nat.card_congr (Equiv.optionCongr Reduction.vertexEquiv), Nat.card_eq_fintype_card]
  simp

/-- The specialization to the existing six-tube collar data. -/
theorem six (before : StarCover Six.Idx Unit Y) (after : StarCover Six.Idx Unit X)
    (old : Collar.Tubes before) (new : ∀ i, after.V i ≃ₜ Collar.New)
    (en : ∀ i, after.E i after.preferred ≃ₜ Collar.Overlap)
    (outside : before.U ≃ₜ after.U) (h : HasEulerCharacteristic ℚ Y (-10)) :
    HasEulerCharacteristic ℚ X 2 := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  have z := surgery before after old.tube new old.overlap en outside h
  rw [six_indices] at z
  norm_num at z
  exact z

end S4Undecidability.SurgeryEuler

end
