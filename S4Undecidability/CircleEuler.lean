module

public import S4Undecidability.Solid
public import OAI.AlgebraicTopology.AugmentedSingular.EulerOpenCover

/-!
# Vanishing of the Euler characteristic of a circle product

Cover the circle by the complements of two points. In the real coordinate
of the first chart their intersection consists of two disjoint intervals.
Thus the open cover formula gives e + e - (e + e), without a Künneth theorem.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.CircleEuler

open OAI.AlgebraicTopology.AugmentedSingular Set Solid

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {e : ℤ}

theorem times_contractible [ContractibleSpace A] (h : HasEulerCharacteristic ℚ X e) :
    HasEulerCharacteristic ℚ (A × X) e :=
  h.homotopyEquiv (contractible_factor X A).symm

def cylinder (s : Set A) (X : Type) : Set (A × X) := Prod.fst ⁻¹' s

def cylinderChart (s : Set A) (X : Type) [TopologicalSpace X] :
    (↥s × X) ≃ₜ ↥(cylinder s X) where
  toFun p := ⟨(p.1.val,p.2),p.1.property⟩
  invFun p := (⟨p.val.1,p.property⟩,p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem cylinders {s t : Set A} (hs : IsOpen s) (ht : IsOpen t) (cov : ∀ a, a ∈ s ∨ a ∈ t)
    {a b c : ℤ} (hu : HasEulerCharacteristic ℚ (↥s × X) a)
    (hv : HasEulerCharacteristic ℚ (↥t × X) b)
    (hi : HasEulerCharacteristic ℚ (↥(s ∩ t) × X) c) :
    HasEulerCharacteristic ℚ (A × X) (a+b-c) := by
  refine HasEulerCharacteristic.open_cover ?_ (hu.homeomorph (cylinderChart s X))
    (hv.homeomorph (cylinderChart t X)) (hi.homeomorph (cylinderChart (s ∩ t) X))
  rw [(show IsOpen (cylinder s X) from hs.preimage continuous_fst).interior_eq,
    (show IsOpen (cylinder t X) from ht.preimage continuous_fst).interior_eq]
  exact fun p _ => cov p.1

def arc (a : ℝ) : Set T := {(a : T)}ᶜ

def clock (a : ℝ) : ↥(Ioo a (a+1)) ≃ₜ ↥(arc a) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toHomeomorphSourceTarget

theorem arc_product (a : ℝ) (h : HasEulerCharacteristic ℚ X e) :
    HasEulerCharacteristic ℚ (↥(arc a) × X) e := by
  let : ContractibleSpace ↥(Ioo a (a+1)) :=
    (convex_Ioo a (a+1)).contractibleSpace ⟨a+1/2, by constructor <;> linarith⟩
  exact (times_contractible h).homeomorph ((clock a).prodCongr (Homeomorph.refl X))

def middle : Ioo (0 : ℝ) (0+1) := ⟨1/2, by norm_num⟩

def cut : Set ℝ := {r | r ∈ Ioo 0 (0+1) ∧ r ≠ 1/2}

def overlapChart : ↥cut ≃ₜ ↥(arc 0 ∩ arc (1/2)) where
  toFun r :=
    let a := clock 0 ⟨r.val,r.property.1⟩
    ⟨a.val,a.property,fun h => r.property.2 (congrArg Subtype.val
      ((clock 0).injective (show a = clock 0 middle from Subtype.ext h)))⟩
  invFun p :=
    let a : arc 0 := ⟨p.val,p.property.1⟩
    let r := (clock 0).symm a
    ⟨r.val,r.property,fun h => p.property.2 (congrArg Subtype.val
      ((clock 0).symm_apply_eq.mp (show r = middle from Subtype.ext h)))⟩
  left_inv r := Subtype.ext (congrArg (Subtype.val : Ioo (0 : ℝ) (0+1) → ℝ) ((clock 0).symm_apply_apply ⟨r.val,r.property.1⟩))
  right_inv p := Subtype.ext (congrArg (Subtype.val : arc 0 → T) ((clock 0).apply_symm_apply ⟨p.val,p.property.1⟩))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp ((clock 0).continuous.comp
      (continuous_subtypeVal.subtype_mk (fun r : cut => r.property.1)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp ((clock 0).symm.continuous.comp
      (continuous_subtypeVal.subtype_mk (fun p : ↥(arc 0 ∩ arc (1/2)) => p.property.1)))

def intervalChart (s : Set ℝ) (hs : s ⊆ cut) :
    ↥s ≃ₜ ↥((Subtype.val : cut → ℝ) ⁻¹' s) where
  toFun r := ⟨⟨r.val,hs r.property⟩,r.property⟩
  invFun r := ⟨r.val.val,r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem cut_product (h : HasEulerCharacteristic ℚ X e) :
    HasEulerCharacteristic ℚ (↥cut × X) (e+e) := by
  let s : Set ℝ := Ioo 0 (1/2)
  let t : Set ℝ := Ioo (1/2) (0+1)
  have hs : s ⊆ cut := fun _ h => ⟨⟨h.1,h.2.trans (by norm_num)⟩,h.2.ne⟩
  have ht : t ⊆ cut := fun _ h => ⟨⟨lt_trans (by norm_num) h.1,h.2⟩,h.1.ne'⟩
  let u := (Subtype.val : cut → ℝ) ⁻¹' s
  let v := (Subtype.val : cut → ℝ) ⁻¹' t
  have cov (r : cut) : r ∈ u ∨ r ∈ v :=
    (lt_or_gt_of_ne r.property.2).imp (fun a => ⟨r.property.1.1,a⟩) (fun a => ⟨a,r.property.1.2⟩)
  let : IsEmpty (↥(u ∩ v) × X) := ⟨fun p => (lt_asymm p.1.property.1.2 p.1.property.2.1)⟩
  let : ContractibleSpace ↥s := (convex_Ioo _ _).contractibleSpace ⟨1/4, by norm_num⟩
  let : ContractibleSpace ↥t := (convex_Ioo _ _).contractibleSpace ⟨3/4, by norm_num⟩
  have hu := (times_contractible h).homeomorph ((intervalChart s hs).prodCongr (Homeomorph.refl X))
  have hv := (times_contractible h).homeomorph ((intervalChart t ht).prodCongr (Homeomorph.refl X))
  simpa only [sub_zero] using cylinders (isOpen_Ioo.preimage continuous_subtypeVal)
    (isOpen_Ioo.preimage continuous_subtypeVal) cov hu hv HasEulerCharacteristic.empty

theorem product (h : HasEulerCharacteristic ℚ X e) :
    HasEulerCharacteristic ℚ (T × X) 0 := by
  have cov (p : T) : p ∈ arc 0 ∨ p ∈ arc (1/2) := by
    by_cases hp : p = ((1/2 : ℝ) : T)
    · subst p; exact Or.inl (clock 0 middle).property
    · exact Or.inr hp
  have hi := (cut_product h).homeomorph (overlapChart.prodCongr (Homeomorph.refl X))
  simpa only [sub_self] using cylinders isOpen_compl_singleton isOpen_compl_singleton
    cov (arc_product 0 h) (arc_product (1/2) h) hi

theorem circle : HasEulerCharacteristic ℚ T 0 :=
  (product (X := Unit) HasEulerCharacteristic.contractible).homeomorph (Homeomorph.prodUnique T Unit)

end S4Undecidability.CircleEuler

end
