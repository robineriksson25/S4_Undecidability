module

public import S4Undecidability.Collar

/-!
# From connected-sum and surgery charts to the group in (2.1)

A punctured summand can be compared with its capped version without a
homotopy equivalence between the two spaces: filling a hole with an open
ball along an S³ collar leaves π₁ unchanged. We do this once for each
summand and simultaneously for the punctured central S⁴.
-/

public section
noncomputable section

namespace S4Undecidability.Puncture

open OAI.AlgebraicTopology.VanKampen
open Collar

abbrev Neck := Spheres.Sphere 3 × ↥(Set.Ioo (0 : ℝ) 1)

theorem neck_sc : SimplyConnectedSpace Neck := by
  have := Spheres.three
  have : ContractibleSpace ↥(Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num⟩
  exact Collar.product_sc

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type}

/-- Induced on traversal-order loops by a homeomorphism and basepoint change. -/
def transport (e : X ≃ₜ Y) (x : X) (y : Y) [PathConnectedSpace Y] : Loops X x ≃* Loops Y y :=
  ((MulEquiv.ofBijective _ (chart_bijective e x)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e x) y)).op

theorem trivial_loops {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : SimplyConnectedSpace B) (e : A ≃ₜ B) (x : A) : Subsingleton (Loops A x) := by
  have := e.toHomotopyEquiv.simplyConnectedSpace
  infer_instance

/-- A finite or infinite disjoint collection of ball caps with spherical collars. -/
structure Caps (P : StarCover ι Unit X) where
  cap : ∀ i, P.V i ≃ₜ Ball 4
  neck : ∀ i, P.E i P.preferred ≃ₜ Neck

/-- Capping induces an isomorphism. The two sides of the boundary map
on the cap side are both trivial, even for a non-simply-connected exterior. -/
def capEquiv (P : StarCover ι Unit X) (h : Caps P) : P.CenterGroup ≃* Loops X P.basepoint := by
  apply MulEquiv.ofBijective P.fromU
  apply Gluing.exterior_bijective
  intro i
  have := ball_contractible 4
  have h₁ : Subsingleton (P.OverlapGroup i P.preferred) :=
    trivial_loops neck_sc (h.neck i) _
  have h₂ : Subsingleton (P.SideGroup i) :=
    trivial_loops (B := Ball 4) inferInstance (h.cap i) _
  exact ⟨fun _ _ _ => h₁.elim _ _, fun _ => ⟨1, h₂.elim _ _⟩⟩

/-- Sphere with holes as center; a product with one hole on each arm.
The identification of the three-manifold groups is left explicit. -/
structure SumCharts (C : StarCover Six.Idx Unit Y) where
  centerCover : StarCover Six.Idx Unit Certificate.Sphere4
  centerCaps : Caps centerCover
  centerChart : C.U ≃ₜ centerCover.U
  neck : ∀ i, C.E i C.preferred ≃ₜ Neck
  M : Six.Idx → Type
  [top : ∀ i, TopologicalSpace (M i)]
  point : ∀ i, M i
  identify : ∀ i, FundamentalGroup (M i) (point i) ≃* Eliminate.Factor i
  capped : ∀ i, StarCover Unit Unit (AddCircle (1 : ℝ) × M i)
  caps : ∀ i, Caps (capped i)
  piece : ∀ i, C.V i ≃ₜ (capped i).U

attribute [instance] SumCharts.top

namespace SumCharts

variable {C : StarCover Six.Idx Unit Y} (d : SumCharts C)

include d in
theorem center_trivial : Subsingleton C.CenterGroup := by
  have := Spheres.four
  let e := (transport d.centerChart C.center d.centerCover.center).trans
    (capEquiv d.centerCover d.centerCaps)
  exact e.injective.subsingleton

def side (i : Six.Idx) : C.SideGroup i ≃* Eliminate.Piece i := by
  let P := d.capped i
  have := P.connected
  let changeBase := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    P.basepoint ((0 : AddCircle (1 : ℝ)), d.point i)).op
  exact (transport (d.piece i) (C.sideBasepoint i) P.center).trans
    ((capEquiv P (d.caps i)).trans
      (changeBase.trans (Pieces.product_piece i 0 (d.point i) (d.identify i))))

/-- The connected-sum group at an arbitrary basepoint of the initial space. -/
def start (y : Y) : Loops Y y ≃* Eliminate.Start :=
  Pieces.start C d.center_trivial (fun i => trivial_loops neck_sc (d.neck i) _)
    d.side y

/-- The complete conditional calculation of π₁. Apart from the original
three-manifold identifications, the input is now geometric chart data and
a check of the attaching words, not assumed isomorphisms for the exteriors,
connected sum, or surgery quotient. -/
theorem surgery (before : StarCover Six.Idx Unit Y) (after : StarCover Six.Idx Unit X)
    (old : Tubes before) (new : ∀ i, after.V i ≃ₜ New)
    (overlap : ∀ i, after.E i after.preferred ≃ₜ Overlap)
    (outside : after.U ≃ₜ before.U)
    (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)
    (words : ∀ i, IsConj (Eliminate.surgeryWord R V i)
      (d.start before.basepoint (before.fromU
        (transport outside after.center before.center (after.left i after.preferred
          (generator (overlap i) (after.overlapBasepoint i after.preferred))))))) :
    Nonempty (FundamentalGroup X after.basepoint ≃* Six.G R V) :=
  Collar.surgery before after old new overlap (transport outside after.center before.center)
    (d.start before.basepoint) R V words

end SumCharts

end S4Undecidability.Puncture

end
