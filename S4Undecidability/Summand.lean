module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Product

/-! # Fundamental groups of the starting summands (Peng, §2)

Use the projections on based loops and Mathlib's winding number. No choice of an
orientation, triangulation or handle decomposition of Y is required for this step.
-/

noncomputable section
public section

namespace S4Undecidability.Summand

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Split the two loop coordinates. Prove bijectivity on the underlying arrows
of the fundamental groupoid; the homomorphism laws come from functoriality. -/
@[expose] def split (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x,y) ≃* FundamentalGroup X x × FundamentalGroup Y y := by
  let f : FundamentalGroup (X × Y) (x,y) →* FundamentalGroup X x × FundamentalGroup Y y :=
    (FundamentalGroup.map (ContinuousMap.fst : C(X × Y, X)) (x,y)).prod
      (FundamentalGroup.map (ContinuousMap.snd : C(X × Y, Y)) (x,y))
  apply MulEquiv.ofBijective f
  constructor
  · intro a b h
    have hl : Path.Homotopic.projLeft a.toPath = Path.Homotopic.projLeft b.toPath :=
      congrArg (fun z => (z.1 : FundamentalGroup X x).toPath) h
    have hr : Path.Homotopic.projRight a.toPath = Path.Homotopic.projRight b.toPath :=
      congrArg (fun z => (z.2 : FundamentalGroup Y y).toPath) h
    apply CategoryTheory.End.ext
    change a.toPath = b.toPath
    exact (Path.Homotopic.prod_projLeft_projRight a.toPath).symm.trans
      ((congrArg₂ Path.Homotopic.prod hl hr).trans
        (Path.Homotopic.prod_projLeft_projRight b.toPath))
  · rintro ⟨a,b⟩
    refine ⟨.of (Path.Homotopic.prod a.toPath b.toPath), Prod.ext ?_ ?_⟩
    · apply CategoryTheory.End.ext
      exact Path.Homotopic.projLeft_prod a.toPath b.toPath
    · apply CategoryTheory.End.ext
      exact Path.Homotopic.projRight_prod a.toPath b.toPath

theorem split_fst (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x,y)) :
    (split x y p).1 = FundamentalGroup.map (ContinuousMap.fst : C(X × Y, X)) (x,y) p :=
  rfl

/-- For a circle of positive period p, each S¹ × Y contributes ℤ × π₁(Y). -/
def circleProduct {p : ℝ} [Fact (0 < p)] (x : AddCircle p) (y : Y) :
    FundamentalGroup (AddCircle p × Y) (x,y) ≃* Multiplicative ℤ × FundamentalGroup Y y :=
  (split x y).trans ((AddCircle.windingNumberIso x).prodCongr (MulEquiv.refl _))

end S4Undecidability.Summand
