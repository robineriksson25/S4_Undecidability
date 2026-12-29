module

public import S4Undecidability.Realization

/-!
# A smooth four-manifold from compatible parametrizations

A chart is the inverse of an open embedding of the whole model space.
If smoothness of a plot can be checked in either parametrization near
each point, the transition maps are smooth wherever defined.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothAtlas

open Topology Set Filter
open scoped Manifold ContDiff Topology

abbrev E := Spheres.E 4

variable {X : Type} [TopologicalSpace X]

structure Param (P : (E → X) → E → Prop) where
  f : E → X
  embedding : IsOpenEmbedding f
  smooth : ∀ (u : E → E) (x : E), ContinuousAt u x → (ContDiffAt ℝ ∞ u x ↔ P (f ∘ u) x)

def Param.chart {P : (E → X) → E → Prop} (p : Param P) : OpenPartialHomeomorph X E :=
  (p.embedding.toOpenPartialHomeomorph p.f).symm

variable (P : (E → X) → E → Prop)
  (locality : ∀ {g h : E → X} {x : E}, g =ᶠ[𝓝 x] h → P g x → P h x)
  (cover : ∀ y : X, ∃ p : Param P, y ∈ range p.f)

@[instance_reducible] def charts : ChartedSpace E X where
  atlas := range (@Param.chart X _ P)
  chartAt x := (cover x).choose.chart
  mem_chart_source x := by
    rw [Param.chart, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact (cover x).choose_spec
  chart_mem_atlas x := ⟨_,rfl⟩

include locality in
theorem transition (p q : Param P) {x : E}
    (hx : x ∈ (p.chart.symm.trans q.chart).source) :
    ContDiffAt ℝ ∞ (p.chart.symm.trans q.chart) x := by
  let u := p.chart.symm.trans q.chart
  apply (q.smooth u x (u.continuousAt hx)).mpr
  have hp : P p.f x := (p.smooth id x continuousAt_id).mp contDiffAt_id
  refine locality ?_ hp
  filter_upwards [u.open_source.mem_nhds hx] with y hy
  exact (q.chart.left_inv hy.2).symm

include locality in
theorem smooth :
    letI := charts P cover
    IsManifold 𝓘(ℝ,E) ∞ X := by
  let _ := charts P cover
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ x hx
  exact (transition P locality p q hx.1).contDiffWithinAt

include locality cover in
theorem manifold : ∃ _c : ChartedSpace E X, IsManifold 𝓘(ℝ,E) ∞ X :=
  ⟨charts P cover, smooth P locality cover⟩

end S4Undecidability.SmoothAtlas

end
