module

public import S4Undecidability.AvoidCircles
public import S4Undecidability.SmoothSum

/-!
# Smooth surgery realization for the six factors of Peng §8

One framed representative per free homotopy class is enough. Disjointness,
simultaneous frames, smoothness of the replacement, its fundamental group
and the integral homology promise are all conclusions.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Framed OAI.AlgebraicTopology VanKampen AugmentedSingular TopologicalSpace
open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]

theorem surgery_words (one : Individual Y) {b : Y} (s : Loops Y b ≃* Eliminate.Start)
    (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex) :
    ∃ d : Tubes Y, (∀ i, Compatible (d.tube i)) ∧ Tubes.Represents s R V d.circle := by
  choose f w h using fun i => circle_of_loop (s.symm (Eliminate.surgeryWord R V i))
  obtain ⟨d,hc,hd⟩ := framed_family one f
  refine ⟨d,hc,fun i => ?_⟩
  obtain ⟨H⟩ := hd i
  refine ⟨w i ▷ Path.Homotopic.Quotient.mk (H.evalAt 0), Or.inl ?_⟩
  rw [move_circle, h, s.apply_symm_apply]

/-- A useful target for triangulation: the manifold need not be simply connected. -/
structure Output (X : Type) [TopologicalSpace X] (c : Family.Code) : Prop where
  closed : Certificate.ClosedFour X
  connected : PathConnectedSpace X
  countable : SecondCountableTopology X
  smooth : ∃ _ : ChartedSpace E X, IsManifold 𝓘(ℝ,E) ∞ X
  integral : FourManifold.IntegralHomologySphere X
  group : ∃ x : X, Nonempty (FundamentalGroup X x ≃* PresentedGroup (Presentation.decode c))

theorem realization [CompactSpace Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {C : StarCover Six.Idx Unit Y} (sum : Construction.Sum C) (one : Individual Y)
    {c : Family.Code} (hc : Certificate.SurgeryCode c) :
    ∃ d : Tubes Y, Output d.Space c := by
  let := C.connected
  obtain ⟨R,V,he⟩ := hc
  obtain ⟨d,hd,h⟩ := surgery_words one (sum.charts.start C.basepoint) R V
  obtain ⟨closed,connected,group,sphere⟩ := d.realization R V sum h
  refine ⟨d,closed,connected,d.secondCountable,smooth d hd,sphere,d.after.basepoint,?_⟩
  rw [he]
  exact group

/-- Only one fixed smooth four-manifold is involved in the remaining
individual framing problem. -/
theorem realize_codes
    (one : letI := Initial.smooth.choose; Individual Initial.Space)
    {c : Family.Code} (hc : Certificate.SurgeryCode c) :
    ∃ d : Tubes Initial.Space, Output d.Space c := by
  let := Initial.smooth.choose
  let := Initial.smooth.choose_spec
  exact realization Initial.charts one hc

end S4Undecidability.SmoothSurgery

end
