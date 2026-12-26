module

public import S4Undecidability.Certificate
public import S4Undecidability.FourHomology

/-!
# Soundness of the homology promise on certificate outputs

The triangulation accepted by the search need not be the particular
manifold produced by surgery. Its own π₁ and Euler characteristic suffice.
-/

@[expose] public section

namespace S4Undecidability.Certificate

open OAI.AlgebraicTopology.AugmentedSingular LocalHomology Presentation

variable {Y : Type} [Primcodable Y] {T : Y → Type} [∀ y, TopologicalSpace (T y)]
  {promise : Y → Prop}

/-- No homology or orientation certificate is required here. The Euler
characteristic refers to singular homology: relating it to a combinatorial
alternating sum on triangulations is a separate obligation. -/
structure ClosedFour (X : Type) [TopologicalSpace X] : Prop where
  compact : CompactSpace X
  hausdorff : T2Space X
  atlas : EuclideanAtlas X 4
  euler : HasEulerCharacteristic ℚ X 2

theorem surgery_homology {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (d : ClosedFour X) {c : Family.Code} (hc : SurgeryCode c) (x : X)
    (g : Nonempty (FundamentalGroup X x ≃* PresentedGroup (decode c))) :
    FourManifold.IntegralHomologySphere X := by
  obtain ⟨R,V,h⟩ := hc
  rw [h] at g
  let := d.compact
  let := d.hausdorff
  exact Monodromy.sixSphere d.atlas x d.euler R V g

/-- Retain the original promise (e.g. valid finite PL codes). No new test,
search step or termination assumption is introduced. -/
def Search.withHomology (s : Search T promise)
    (closed : ∀ c n, SurgeryCode c → s.check c n → ClosedFour (T (s.extract n))) :
    Search T (fun y => promise y ∧ FourManifold.IntegralHomologySphere (T y)) where
  check := s.check
  verify := s.verify
  extract := s.extract
  compute := s.compute
  complete := s.complete
  sound c n hc hn := by
    obtain ⟨p,pc,x,g⟩ := s.sound c n hc hn
    exact ⟨⟨p, surgery_homology (closed c n hc hn) hc x g⟩,pc,x,g⟩

end S4Undecidability.Certificate
