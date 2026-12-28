module

public import S4Undecidability.JoinBalls
public import S4Undecidability.ChooseBalls
public import S4Undecidability.Representatives

/-!
# The initial four-manifold of Peng §2 for the six factors of §8

There is one fixed connected sum, independent of both input words.
Each arm uses the filling at its own prime, with its own fundamental group.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Initial

open SumGeometry Construction Puncture TopologicalSpace
open OAI.AlgebraicTopology VanKampen AugmentedSingular

local instance vertices : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
local instance sphere_pc : PathConnectedSpace Certificate.Sphere4 := by
  let := Spheres.four
  infer_instance
local instance arm_pc (i : Six.Idx) : PathConnectedSpace (Summand₃ i) :=
  FilledSpace.connected _
local instance arm_t2 (i : Six.Idx) : T2Space (Summand₃ i) := FilledSpace.hausdorff _
local instance arm_compact (i : Six.Idx) : CompactSpace (Summand₃ i) := FilledSpace.compact _
local instance arm_countable (i : Six.Idx) : SecondCountableTopology (Summand₃ i) :=
  FilledSpace.secondCountable _

def data := SumGeometry.join central arms

abbrev Space := data.Space

def cover : StarCover Six.Idx Unit Space := by
  let := central.connected_outside
  let conn (i : Six.Idx) := (arms i).connected_outside
  let := neck_sc
  exact data.cover central.cover.center (fun i => (arms i).cover.center) (Classical.arbitrary Neck)

def charts : Construction.Sum cover where
  central := central.cover
  centralCaps := central.caps
  centralChart := data.centerChart
  neck i := data.edgeChart i
  product i := (arms i).cover
  caps i := (arms i).caps
  piece i := data.sideChart i

instance compact : CompactSpace Space := SumGeometry.compact central arms
instance hausdorff : T2Space Space := SumGeometry.hausdorff central arms
instance connected : PathConnectedSpace Space := cover.connected
instance secondCountable : SecondCountableTopology Space := data.secondCountable

theorem atlas : LocalHomology.EuclideanAtlas Space 4 := charts.atlas
theorem euler : HasEulerCharacteristic ℚ Space (-10) := charts.euler

/-- The factor markings are the ones used to interpret the surgery words. -/
def marking : Loops Space cover.basepoint ≃* Eliminate.Start := charts.charts.start _

theorem fundamentalGroup (x : Space) :
    Nonempty (FundamentalGroup Space x ≃* Eliminate.Start) :=
  ⟨(MulEquiv.inv' _).trans (charts.charts.start x)⟩

/-- The sole remaining input to this topological realization is simultaneous
framed approximation on this one explicit space, not on all four-manifolds. -/
theorem realize_codes (approx : Framed.FramedApproximation Space)
    {c : Family.Code} (hc : Certificate.SurgeryCode c) :
    ∃ d : Framed.Tubes Space, Certificate.ClosedFour d.Space ∧ PathConnectedSpace d.Space ∧
      FourManifold.IntegralHomologySphere d.Space ∧
      ∃ x : d.Space, Nonempty (FundamentalGroup d.Space x ≃* PresentedGroup (Presentation.decode c)) :=
  Framed.realize_codes charts approx hc

end S4Undecidability.Initial

end
