module

public import S4Undecidability.CertifiedHomology
public import S4Undecidability.CoreLoop
public import S4Undecidability.ClosedReplacement

/-!
# Surgery on six framed circles (Peng, Proposition 2.1)

The inputs live entirely on the initial connected sum. In particular
there is no assumption on the existence, topology, boundary loops or
homology of a post-surgery space.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed.Tubes

open OAI.AlgebraicTopology VanKampen AugmentedSingular TopologicalSpace
open Subgroup

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [PathConnectedSpace Y]
  (d : Tubes Y) {b : Y} (s : Loops Y b ≃* Eliminate.Start)
  (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)

/-- Only the free homotopy class up to reversal of each parametrized core
is prescribed. A witness path starts at the common basepoint. -/
def Represents (circles : Six.Idx → C(Solid.T,Y)) : Prop :=
  ∀ i, ∃ w : Arrow b (circles i 0),
    let a := s (mapBasedLoops (circles i) w Oriented.once)
    IsConj (Eliminate.surgeryWord R V i) a ∨ IsConj (Eliminate.surgeryWord R V i) a⁻¹

omit [T2Space Y] [PathConnectedSpace Y] in
private theorem rebased {a : Y} (p : Arrow b a) (f : C(Solid.T,Y)) (w : Arrow b (f 0)) :
    PathDescent.changeBasepoint p (mapBasedLoops f (p.symm ▷ w) Oriented.once) =
      mapBasedLoops f w Oriented.once := by
  apply toPathClass_injective
  change (p ▷ toPathClass (mapBasedLoops f (p.symm ▷ w) Oriented.once)) ▷ p.symm = _
  simp [Path.Homotopic.Quotient.trans_assoc]

theorem group (h : Represents s R V d.circle) :
    Nonempty (FundamentalGroup d.Space d.after.basepoint ≃* Six.G R V) := by
  let p : Arrow b d.before.basepoint := ⟦PathConnectedSpace.somePath _ _⟧
  let e := (PathDescent.changeBasepoint p).trans s
  apply Gluing.six d.before d.after d.tubes.bijective _ d.forward.symm e R V
  · intro i
    obtain ⟨z,hz,eq⟩ := d.killed i
    obtain ⟨w,hw⟩ := h i
    have hc := e.toMonoidHom.map_isConj (d.core_compare i (p.symm ▷ w))
    have claim : IsConj (s (mapBasedLoops (d.circle i) w Oriented.once))
        (e (d.before.fromU (d.forward.symm (d.after.left i () z)))) := by
      rw [eq, ← rebased p (d.circle i) w]
      exact hc
    rcases hw with h | h
    · exact ⟨z,hz,h.trans claim⟩
    · refine ⟨z⁻¹,by rw [zpowers_inv,hz],?_⟩
      rw [map_inv,map_inv]
      apply h.trans
      obtain ⟨g,hg⟩ := isConj_iff.mp claim
      exact isConj_iff.mpr ⟨g, (conj_inv.symm.trans (congrArg Inv.inv hg))⟩
  · intro i
    have := Collar.new_sc
    have := (d.replacement.new i).toHomotopyEquiv.simplyConnectedSpace
    exact inferInstanceAs (Subsingleton (Loops (d.after.V i) (d.after.sideBasepoint i)))

variable {C : StarCover Six.Idx Unit Y} (sum : Construction.Sum C)

include sum in
theorem euler : HasEulerCharacteristic ℚ d.Space 2 :=
  Construction.euler sum d.before d.after d.replacement

include sum in
theorem atlas : LocalHomology.EuclideanAtlas d.Space 4 :=
  Construction.atlas sum d.before d.after d.replacement

theorem realization [CompactSpace Y]
    (h : Represents (sum.charts.start C.basepoint) R V d.circle) :
    Certificate.ClosedFour d.Space ∧ PathConnectedSpace d.Space ∧
    Nonempty (FundamentalGroup d.Space d.after.basepoint ≃* Six.G R V) ∧
    FourManifold.IntegralHomologySphere d.Space := by
  let := d.hausdorff
  let := d.compact
  let := d.after.connected
  have g := d.group _ R V h
  exact ⟨⟨d.compact, d.hausdorff, d.atlas sum, d.euler sum⟩,d.after.connected,g,
    Monodromy.sixSphere (d.atlas sum) _ (d.euler sum) R V g⟩

end S4Undecidability.Framed.Tubes

end
