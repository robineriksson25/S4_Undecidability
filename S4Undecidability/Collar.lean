module

public import S4Undecidability.Tube
public import S4Undecidability.Pieces
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! # Open collar charts for the six surgeries

A side chart is on a whole open tube, not on a closed disk.
Only the angular coordinate of the pre-surgery inclusion matters. No
compatibility is required of the disk coordinates. On the other side we
track the oriented circle generator, allowing the chart to choose its sign.
-/

public section
noncomputable section

namespace S4Undecidability.Collar

open OAI.AlgebraicTopology.VanKampen
open scoped ContinuousMap

abbrev Ball (n : ℕ) := ↥(Metric.ball (0 : Spheres.E n) 1)
abbrev Band := Spheres.Sphere 2 × ↥(Set.Ioo (0 : ℝ) 1)
abbrev Old := AddCircle (1 : ℝ) × Ball 3
abbrev New := Ball 2 × Spheres.Sphere 2
abbrev Overlap := AddCircle (1 : ℝ) × Band

theorem ball_contractible (n : ℕ) : ContractibleSpace (Ball n) :=
  (convex_ball (0 : Spheres.E n) 1).contractibleSpace
    ⟨0, Metric.mem_ball_self (by norm_num)⟩

theorem product_sc {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] [SimplyConnectedSpace B] : SimplyConnectedSpace (A × B) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  exact Certificate.simply_connected (a,b) (Tube.projection a b).injective.subsingleton

theorem band_sc : SimplyConnectedSpace Band := by
  have := Spheres.two
  have : ContractibleSpace ↥(Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num⟩
  exact product_sc

theorem new_sc : SimplyConnectedSpace New := by
  have := Spheres.two
  have := ball_contractible 2
  exact product_sc

variable {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

/-- A change of charts induces an isomorphism at the given basepoint. -/
theorem chart_bijective (e : A ≃ₜ B) (x : A) :
    Function.Bijective (FundamentalGroup.map e.toContinuousMap x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  let p := FundamentalGroupoid.mk x
  have h := E.fullyFaithfulFunctor.map_bijective p p
  constructor
  · intro u v he
    apply CategoryTheory.End.ext
    exact h.1 (congrArg CategoryTheory.End.asHom he)
  · intro y
    obtain ⟨z,hz⟩ := h.2 y.asHom
    exact ⟨.of z, CategoryTheory.End.ext hz⟩

private theorem comp_map (f : C(A,B)) (g : C(B,D)) (x : A) :
    (FundamentalGroup.map (g.comp f) x : _ → _) =
      FundamentalGroup.map g (f x) ∘ FundamentalGroup.map f x := by
  funext z
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.map_comp (p := z.toPath) (f := f) (g := g)

/-- The angular map in a chart with simply connected fibers. -/
@[expose] def angular (e : A ≃ₜ (AddCircle (1 : ℝ) × B)) : C(A,AddCircle (1 : ℝ)) :=
  ContinuousMap.fst.comp e.toContinuousMap

theorem angular_bijective [SimplyConnectedSpace B]
    (e : A ≃ₜ (AddCircle (1 : ℝ) × B)) (x : A) :
    Function.Bijective (FundamentalGroup.map (angular e) x) := by
  rw [angular, comp_map]
  exact (Tube.projection (e x).1 (e x).2).bijective.comp (chart_bijective e x)

/-- The overlap-to-tube inclusion before surgery is bijective on loops
even when the two basepoints are connected by a nonconstant path. -/
theorem before_map (e : A ≃ₜ Overlap) (v : B ≃ₜ Old) (f : C(A,B))
    (angle : (angular v).comp f = angular e)
    (x : A) (y : B) (p : Arrow y (f x)) : Function.Bijective (mapBasedLoops f p) := by
  have := ball_contractible 3
  have := band_sc
  apply Tube.based_bijective
  apply ((angular_bijective v (f x)).of_comp_iff' _).mp
  rw [← comp_map]
  have he := angular_bijective e x
  rw [← angle] at he
  exact he

def winding (e : A ≃ₜ Overlap) (x : A) : Loops A x ≃* Multiplicative ℤ := by
  have := band_sc
  let iso := MulEquiv.ofBijective _ (angular_bijective e x)
  exact (MulEquiv.inv' _).symm.trans (iso.trans (AddCircle.windingNumberIso _))

def generator (e : A ≃ₜ Overlap) (x : A) : Loops A x :=
  (winding e x).symm (Multiplicative.ofAdd 1)

theorem generates (e : A ≃ₜ Overlap) (x : A) : Subgroup.zpowers (generator e x) = ⊤ := by
  apply top_unique
  intro g _
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨(winding e x g).toAdd, (winding e x).injective ?_⟩
  rw [generator, map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul]
  simp

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Data from old collar charts. -/
structure Tubes (P : StarCover Six.Idx Unit Y) where
  tube : ∀ i, P.V i ≃ₜ Old
  overlap : ∀ i, P.E i P.preferred ≃ₜ Overlap
  angle : ∀ i, (angular (tube i)).comp (P.rightInclusion i P.preferred) = angular (overlap i)

theorem Tubes.bijective {P : StarCover Six.Idx Unit Y} (u : Tubes P) (i : Six.Idx) :
    Function.Bijective (P.right i P.preferred) :=
  before_map (u.overlap i) (u.tube i) _ (u.angle i) _ _ (P.rightPath i P.preferred)

/-- Compute π₁ from tube charts, the identification of the two exteriors,
and the conjugacy classes of the actual attaching circles. -/
theorem surgery (before : StarCover Six.Idx Unit Y) (after : StarCover Six.Idx Unit X)
    (old : Tubes before) (new : ∀ i, after.V i ≃ₜ New)
    (overlap : ∀ i, after.E i after.preferred ≃ₜ Overlap)
    (outside : after.CenterGroup ≃* before.CenterGroup)
    (start : Loops Y before.basepoint ≃* Eliminate.Start)
    (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)
    (words : ∀ i, IsConj (Eliminate.surgeryWord R V i)
      (start (before.fromU (outside (after.left i after.preferred
        (generator (overlap i) (after.overlapBasepoint i after.preferred))))))) :
    Nonempty (FundamentalGroup X after.basepoint ≃* Six.G R V) := by
  apply Gluing.six before after old.bijective _ outside start R V
  · intro i
    exact ⟨_, generates (overlap i) _, words i⟩
  · intro i
    have := new_sc
    have := (new i).toHomotopyEquiv.simplyConnectedSpace
    exact inferInstanceAs (Subsingleton (Loops (after.V i) (after.sideBasepoint i)))

end S4Undecidability.Collar

end
