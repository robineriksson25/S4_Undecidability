module

public import S4Undecidability.Filling
public import S4Undecidability.OpenStar

/-!
# A space realizing the three fillings in Lemma 3.1

Glue the punctured solid tori to the three open ends. The complement of
the central chart consists precisely of the three core circles.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Pants Attaching EndChart Peripheral Plane Cuffs Topology Set

abbrev Disk := Collar.Ball 2
abbrev punctured : Set Disk := {y | y.val ≠ 0}

def iso := Complex.orthonormalBasisOneI.repr

def toDisk (x : Circle × Band) : Spheres.E 2 := iso (x.2.val • (x.1 : ℂ))

theorem norm_toDisk (x : Circle × Band) : ‖toDisk x‖ = x.2.val := by
  rw [toDisk, iso.norm_map, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos x.2.property.1]

def radius (y : punctured) : Band :=
  ⟨‖y.val.val‖, norm_pos_iff.mpr y.property, mem_ball_zero_iff.mp y.val.property⟩

theorem radius_pos (y : punctured) : 0 < ‖y.val.val‖ := (radius y).property.1

def angle (y : punctured) : Circle :=
  ⟨‖y.val.val‖⁻¹ • iso.symm y.val.val, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, iso.symm.norm_map, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (radius_pos y)), inv_mul_cancel₀ (radius_pos y).ne']⟩

def diskPolar : Circle × Band ≃ₜ ↥punctured where
  toFun x := ⟨⟨toDisk x, mem_ball_zero_iff.mpr (by rw [norm_toDisk]; exact x.2.property.2)⟩,
    norm_pos_iff.mp (by rw [norm_toDisk]; exact x.2.property.1)⟩
  invFun y := (angle y,radius y)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖toDisk x‖⁻¹ • iso.symm (toDisk x) = (x.1 : ℂ)
      rw [norm_toDisk, toDisk, iso.symm_apply_apply, inv_smul_smul₀ x.2.property.1.ne']
    · exact Subtype.ext (norm_toDisk x)
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    change iso (‖y.val.val‖ • ‖y.val.val‖⁻¹ • iso.symm y.val.val) = y.val.val
    rw [smul_inv_smul₀ (radius_pos y).ne', iso.apply_symm_apply]
  continuous_toFun := by unfold toDisk; fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have hn : ∀ y : punctured, ‖y.val.val‖ ≠ 0 := fun y => (radius_pos y).ne'
      exact (Continuous.inv₀ (by fun_prop) hn).smul (by fun_prop)
    · apply Continuous.subtype_mk; fun_prop

def diskChart : T × Band ≃ₜ ↥punctured :=
  ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).prodCongr
    (Homeomorph.refl Band)).trans diskPolar

def right : Overlap → Interior := Prod.map id (Subtype.val ∘ diskChart)

theorem open_right : IsOpenEmbedding right := by
  have ho : IsOpen punctured := isOpen_ne_fun continuous_subtypeVal continuous_const
  exact (Homeomorph.refl T).isOpenEmbedding.prodMap (ho.isOpenEmbedding_subtypeVal.comp diskChart.isOpenEmbedding)

def left (m : MatrixData) (i : Port) : Overlap → Base :=
  Prod.map Subtype.val id ∘ attach m i

theorem open_left (m : MatrixData) (i : Port) : IsOpenEmbedding (left m i) := by
  have ho : IsOpen (restrict (annulus i)) := (open_annulus i).preimage continuous_subtypeVal
  exact (ho.isOpenEmbedding_subtypeVal.prodMap (Homeomorph.refl T).isOpenEmbedding).comp (attach m i).isOpenEmbedding

def data (m : Port → MatrixData) : OpenStar.Data Port Base Interior Overlap where
  left i := left (m i) i
  right := right
  open_left i := open_left _ i
  open_right := open_right
  apart := by
    intro i j h
    apply disjoint_left.mpr
    rintro x ⟨y,hy⟩ ⟨z,hz⟩
    have hi : x.1.val ∈ annulus i := by rw [← hy]; exact (attach (m i) i y).1.property
    have hj : x.1.val ∈ annulus j := by rw [← hz]; exact (attach (m j) j z).1.property
    exact disjoint_left.mp (annuli_disjoint h) hi hj

variable (m : Port → MatrixData)

abbrev Space := (data m).Space

def cover : OAI.AlgebraicTopology.VanKampen.StarCover Port Unit (Space m) := by
  letI := Plane.cover.connected
  letI := Collar.ball_contractible 2
  letI : ContractibleSpace Band := (convex_Ioo (0 : ℝ) 1).contractibleSpace
    ⟨1/2, by norm_num⟩
  exact (data m).cover origin (0,⟨0,Metric.mem_ball_self (by norm_num)⟩)
    (0,0,⟨1/2,by norm_num⟩)

def charts : Charts (cover m) where
  tube := (data m).sideChart
  collar := (data m).edgeChart
  angle i := by
    apply ContinuousMap.ext
    intro y
    obtain ⟨z,rfl⟩ := ((data m).edgeChart i).symm.surjective y
    have h : (cover m).rightInclusion i (cover m).preferred
        (((data m).edgeChart i).symm z) =
        ((data m).sideChart i).symm ((data m).right z) :=
      Subtype.ext ((data m).seam i z).symm
    change ((data m).sideChart i ((cover m).rightInclusion i (cover m).preferred
      (((data m).edgeChart i).symm z))).1 =
        ((data m).edgeChart i (((data m).edgeChart i).symm z)).1
    rw [h, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rfl

theorem center_transition (i : Port) (x : Overlap) :
    (data m).centerChart ((cover m).leftInclusion i (cover m).preferred
      (((charts m).collar i).symm x)) = left (m i) i x :=
  (data m).centerChart.apply_symm_apply _

theorem connected : PathConnectedSpace (Space m) := (cover m).connected

/-- The gluing space exists for every prime in the family. In particular
there are no chart or boundary-word hypotheses in this group calculation. -/
theorem fundamentalGroup {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q) :
    Nonempty (FundamentalGroup (Space (filling prime hq)) (cover (filling prime hq)).basepoint ≃*
      Lift.FillingGroup q (Lift.slope q)) :=
  Filling.group_of_transition _ (charts _) (data _).centerChart prime hq
    (center_transition (filling prime hq))

end S4Undecidability.FilledSpace

end
