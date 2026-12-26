module

public import S4Undecidability.Pants
public import S4Undecidability.Puncture

/-! # Solid torus charts and the meridian kernel (Peng §3)

The first circle is the longitude of the solid torus and the second is its
meridian. We need not assume that the longitude maps injectively on the
pair-of-pants side. The based paths used by van Kampen are arbitrary.
-/

public section
noncomputable section

namespace S4Undecidability.Solid

open OAI.AlgebraicTopology.VanKampen Subgroup
open Pants

abbrev T := AddCircle (1 : ℝ)
abbrev Z := Multiplicative ℤ
abbrev Band := ↥(Set.Ioo (0 : ℝ) 1)
abbrev Interior := T × Collar.Ball 2
abbrev Overlap := T × (T × Band)

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- A basepoint path acts by an invertible change of coordinates on loops. -/
def slide {x y : B} (p : Arrow y x) : Loops B x ≃* Loops B y := by
  let f := ContinuousMap.id B
  have hf : Function.Bijective (FundamentalGroup.map f x) :=
    Collar.chart_bijective (Homeomorph.refl B) x
  exact MulEquiv.ofBijective _ (Tube.based_bijective f x y p hf)

theorem slide_map (f : C(A,B)) (x : A) (y : B) (p : Arrow y (f x)) (a : Loops A x) :
    slide p (MulOpposite.op (FundamentalGroup.map f x (MulOpposite.unop a))) =
      mapBasedLoops f p a := by
  apply toPathClass_injective
  change toPathClass (mapBasedLoops (ContinuousMap.id B) p
    (MulOpposite.op (FundamentalGroup.map f x (MulOpposite.unop a)))) = _
  rw [toPathClass_mapBasedLoops]
  change (p ▷ ((toPathClass a).map f).map (ContinuousMap.id B) ▷ p.symm) = _
  rw [← Path.Homotopic.Quotient.map_comp]
  rfl

def coordinates (e : A ≃ₜ Overlap) (x : A) : Loops A x ≃* Z × Z := by
  have : ContractibleSpace Band := (convex_Ioo (0 : ℝ) 1).contractibleSpace
    ⟨1/2, by norm_num⟩
  let z := e x
  let first := AddCircle.windingNumberIso z.1
  let second := (Tube.projection z.2.1 z.2.2).trans (AddCircle.windingNumberIso z.2.1)
  let coord := ((MulEquiv.ofBijective _ (Collar.chart_bijective e x)).trans
    (Summand.split z.1 z.2)).trans (first.prodCongr second)
  exact coord.op.trans MulOpposite.opMulEquiv.symm

/-- A torus at constant collar height has precisely the two projected windings.
Transport the projected paths together with their common basepoint. -/
theorem coordinates_slice (e : A ≃ₜ Overlap) (u : C(T × T,A)) (t : Band)
    (hu : ∀ x, e (u x) = (x.1,x.2,t)) (p : Path (0 : T × T) 0) :
    coordinates e (u 0) (toLoop (Path.Homotopic.Quotient.mk (p.map u.continuous))) =
      (AddCircle.windingNumberIso (0 : T) (FundamentalGroup.fromPath ⟦p.map continuous_fst⟧),
       AddCircle.windingNumberIso (0 : T) (FundamentalGroup.fromPath ⟦p.map continuous_snd⟧)) := by
  let slice : C(T × T,Overlap) := ⟨fun x => (x.1,x.2,t), by fun_prop⟩
  have he : e (u 0) = slice 0 := hu 0
  change (AddCircle.windingNumberIso (e (u 0)).1 (FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (p.map u.continuous)).map e.toContinuousMap).map
        ContinuousMap.fst)),
    AddCircle.windingNumberIso (e (u 0)).2.1 (FundamentalGroup.fromPath
      ((((Path.Homotopic.Quotient.mk (p.map u.continuous)).map e.toContinuousMap).map
        ContinuousMap.snd).map ContinuousMap.fst))) = _
  simp only [← Path.Homotopic.Quotient.mk_map]
  have he' : (p.map u.continuous).map e.continuous =
      (p.map slice.continuous).cast he he := by
    apply Path.ext; funext t; exact hu (p t)
  let aux (x : Overlap) (l : Path x x) :=
    (AddCircle.windingNumberIso x.1 (FundamentalGroup.fromPath ⟦l.map continuous_fst⟧),
     AddCircle.windingNumberIso x.2.1
       (FundamentalGroup.fromPath ⟦(l.map continuous_snd).map continuous_fst⟧))
  have cast_eq {x y : Overlap} (h : x = y) (l : Path y y) :
      aux x (l.cast h h) = aux y l := by subst y; rfl
  exact (congrArg (aux _) he').trans (cast_eq _ _)

def core (v : B ≃ₜ Interior) (x : B) : Loops B x ≃* Z := by
  have := Collar.ball_contractible 2
  let e := (MulEquiv.ofBijective _ (Collar.angular_bijective v x)).trans
    (AddCircle.windingNumberIso (v x).1)
  exact e.op.trans MulOpposite.opMulEquiv.symm

private theorem first_coord (e : A ≃ₜ Overlap) (x : A) (a : Loops A x) :
    (coordinates e x a).1 = AddCircle.windingNumberIso (e x).1
      (FundamentalGroup.map (Collar.angular e) x (MulOpposite.unop a)) := by
  change AddCircle.windingNumberIso (e x).1
    (Summand.split (e x).1 (e x).2
      (FundamentalGroup.map e.toContinuousMap x (MulOpposite.unop a))).1 = _
  apply congrArg (AddCircle.windingNumberIso (e x).1)
  apply CategoryTheory.End.ext
  exact (Path.Homotopic.Quotient.map_comp (p := (MulOpposite.unop a).toPath)
    (f := e.toContinuousMap) (g := ContinuousMap.fst)).symm

/-- In the chart and with basepoints aligned, inclusion on loops is the
first projection ℤ × ℤ → ℤ. -/
theorem commutes (e : A ≃ₜ Overlap) (v : B ≃ₜ Interior) (f : C(A,B))
    (angle : (Collar.angular v).comp f = Collar.angular e)
    (x : A) (y : B) (p : Arrow y (f x)) (a : Loops A x) :
    core v (f x) ((slide p).symm (mapBasedLoops f p a)) = (coordinates e x a).1 := by
  rw [← slide_map, MulEquiv.symm_apply_apply, first_coord]
  let z := MulOpposite.unop a
  let read (g : C(A,T)) := AddCircle.windingNumberIso (g x) (FundamentalGroup.map g x z)
  change AddCircle.windingNumberIso (Collar.angular v (f x))
    (FundamentalGroup.map (Collar.angular v) (f x) (FundamentalGroup.map f x z)) =
    read (Collar.angular e)
  rw [← angle]
  apply congrArg
  apply CategoryTheory.End.ext
  exact (Path.Homotopic.Quotient.map_comp (p := z.toPath)
    (f := f) (g := Collar.angular v)).symm

@[expose] def meridian (e : A ≃ₜ Overlap) (x : A) : Loops A x :=
  (coordinates e x).symm (1, Multiplicative.ofAdd 1)

theorem boundary (e : A ≃ₜ Overlap) (v : B ≃ₜ Interior) (f : C(A,B))
    (angle : (Collar.angular v).comp f = Collar.angular e)
    (x : A) (y : B) (p : Arrow y (f x)) :
    Function.Surjective (mapBasedLoops f p) ∧
      (mapBasedLoops f p).ker = zpowers (meridian e x) := by
  let u := coordinates e x
  let d := (slide p).symm.trans (core v (f x))
  have eq (a) : d (mapBasedLoops f p a) = (u a).1 := commutes e v f angle x y p a
  have hm : u (meridian e x) = (1, Multiplicative.ofAdd 1) := u.apply_symm_apply _
  constructor
  · intro b
    refine ⟨u.symm (d b,1),d.injective ?_⟩
    rw [eq, u.apply_symm_apply]
  · apply le_antisymm
    · intro a ha
      have h : (u a).1 = 1 := by rw [← eq, MonoidHom.mem_ker.mp ha, map_one]
      apply mem_zpowers_iff.mpr
      refine ⟨(u a).2.toAdd,u.injective ?_⟩
      rw [map_zpow, hm]
      apply Prod.ext
      · simp [h]
      · simp [← ofAdd_zsmul]
    · apply zpowers_le.mpr
      rw [MonoidHom.mem_ker, ← d.injective.eq_iff, eq, hm, map_one d]

variable {Y : Type} [TopologicalSpace Y] (P : StarCover Port Unit Y)

/-- Coordinates on the three open solid tori and their open boundary collars. -/
structure Charts where
  tube : ∀ i, P.V i ≃ₜ Interior
  collar : ∀ i, P.E i P.preferred ≃ₜ Overlap
  angle : ∀ i, (Collar.angular (tube i)).comp (P.rightInclusion i P.preferred) =
    Collar.angular (collar i)

/-- Unlike the noncommutative surface group, the circle group admits an
order-preserving identification of opposite groups without inverting the
underlying loop. Cancel the inversion introduced by the product conversion. -/
private def reverseWinding : Z ≃* Z where
  toFun z := z⁻¹
  invFun z := z⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

/-- The surface marking already reads a Mathlib loop via its inverse in
traversal order (Seams.surface). Use the *positive* winding for the fiber. -/
def center {M : Type} [TopologicalSpace M] (chart : P.U ≃ₜ (M × T))
    (surface : FundamentalGroup M (chart P.center).1 ≃* FreeGroup Bool) :
    Pants.Product ≃* P.CenterGroup := by
  let x := chart P.center
  let intoProduct := MulEquiv.ofBijective _ (Collar.chart_bijective chart P.center)
  let e := (intoProduct.trans (Summand.split x.1 x.2)).trans
    (surface.prodCongr ((AddCircle.windingNumberIso x.2).trans reverseWinding))
  exact e.symm.trans (MulEquiv.inv' _)

/-- Check both signs on an arbitrary loop, not just on a chosen generator. -/
theorem center_coordinates {M : Type} [TopologicalSpace M] (chart : P.U ≃ₜ (M × T))
    (surface : FundamentalGroup M (chart P.center).1 ≃* FreeGroup Bool)
    (z : P.CenterGroup) :
    let x := chart P.center
    let pair := Summand.split x.1 x.2
      (FundamentalGroup.map chart.toContinuousMap P.center (MulOpposite.unop z))
    (center P chart surface).symm z =
      (surface (pair.1)⁻¹, AddCircle.windingNumberIso x.2 pair.2) := by
  let x := chart P.center
  let e := (MulEquiv.ofBijective _ (Collar.chart_bijective chart P.center)).trans
    (Summand.split x.1 x.2)
  change (surface (e (MulOpposite.unop z)⁻¹).1,
    (AddCircle.windingNumberIso x.2 (e (MulOpposite.unop z)⁻¹).2)⁻¹) =
    (surface ((e (MulOpposite.unop z)).1)⁻¹, AddCircle.windingNumberIso x.2 (e (MulOpposite.unop z)).2)
  rw [map_inv e, Prod.fst_inv, Prod.snd_inv, map_inv, map_inv, inv_inv]

/-- All hypotheses about the maps to the solid tori have been discharged
by the charts. The input on the center side is the geometric identification
of the three meridian slopes, allowing base-path conjugation. -/
theorem group_of_charts (d : Charts P) {M : Type} [TopologicalSpace M]
    (chart : P.U ≃ₜ (M × T))
    (surface : FundamentalGroup M (chart P.center).1 ≃* FreeGroup Bool)
    (q : ℕ) (β : ℤ)
    (slopes : ∀ i, IsConj (center P chart surface (read (slopeWord q β i)))
      (P.left i P.preferred (meridian (d.collar i) (P.overlapBasepoint i P.preferred)))) :
    Nonempty (FundamentalGroup Y P.basepoint ≃* Lift.FillingGroup q β) := by
  have maps (i : Port) := boundary (d.collar i) (d.tube i)
    (P.rightInclusion i P.preferred) (d.angle i) _ _ (P.rightPath i P.preferred)
  exact Pants.filling_group P (center P chart surface) q β (fun i => (maps i).1)
    (fun i => ⟨_, (maps i).2, slopes i⟩)

end S4Undecidability.Solid

end
