module

public import S4Undecidability.Realization

/-! # Smooth product charts for the six starting summands -/

@[expose] public section
noncomputable section

namespace S4Undecidability.Construction

open Solid FilledSpace Topology Set Filter
open scoped Manifold ContDiff Topology

/-- The selected local inverses on the period-one circle have smooth transitions.
Use the local phase-lifting lemma on the first coordinate of the three-space
model and then restrict back to the real axis. -/
theorem time_transition (s t : T) {x : ℝ}
    (hx : x ∈ ((timeCharts.chartAt s).symm.trans (timeCharts.chartAt t)).source) :
    ContDiffAt ℝ ∞ ((timeCharts.chartAt s).symm.trans (timeCharts.chartAt t)) x := by
  let e := (timeCharts.chartAt s).symm.trans (timeCharts.chartAt t)
  let a : Model₃ := (x,0)
  have hc : ContinuousAt (fun p : Model₃ => e p.1) a :=
    (e.continuousAt hx).comp continuousAt_fst
  have hp : ContDiffAt ℝ ∞ (fun p : Model₃ => phase (e p.1 : T)) a := by
    apply (phase_smooth (contDiffAt_fst (p := a))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst (e.open_source.mem_nhds hx)] with p h
    apply congrArg phase
    rw [← time_symm t (e p.1)]
    exact ((timeCharts.chartAt t).left_inv h.2).trans (time_symm s _)
  have hi : ContDiffAt ℝ ∞ (fun t : ℝ => (t,(0 : ℝ × ℝ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (phase_lift hc hp).comp (f := fun t : ℝ => (t,(0 : ℝ × ℝ))) x hi

def productModel : (ℝ × Model₃) ≃L[ℝ] Spheres.E 4 :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod, dimension]; simp [Spheres.E])

variable (i : Six.Idx)

def productChart (p : T × Summand₃ i) :
    OpenPartialHomeomorph (T × Summand₃ i) (Spheres.E 4) :=
  ((timeCharts.chartAt p.1).prod ((manifoldCharts (matrices i)).chartAt p.2)).transHomeomorph
    productModel.toHomeomorph

@[instance_reducible] def productCharts : ChartedSpace (Spheres.E 4) (T × Summand₃ i) where
  atlas := range (productChart i)
  chartAt := productChart i
  mem_chart_source p := ⟨timeCharts.mem_chart_source p.1,
    (manifoldCharts (matrices i)).mem_chart_source p.2⟩
  chart_mem_atlas p := mem_range_self p

theorem product_smooth :
    letI := productCharts i
    IsManifold 𝓘(ℝ, Spheres.E 4) ∞ (T × Summand₃ i) := by
  let _ := productCharts i
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ x hx
  let a := productModel.symm x
  let m := manifoldCharts (matrices i)
  have h₁ := time_transition p.1 q.1 (x := a.1) ⟨hx.1.1.1,hx.1.2.1⟩
  have h₂ := smooth_transition (matrices i) (m.chartAt p.2) (m.chartAt q.2)
    (m.chart_mem_atlas p.2) (m.chart_mem_atlas q.2) (x := a.2) ⟨hx.1.1.2,hx.1.2.2⟩
  have h := (h₁.comp a contDiffAt_fst).prodMk (h₂.comp a contDiffAt_snd)
  exact (productModel.contDiff.contDiffAt.comp x
    (h.comp x productModel.symm.contDiff.contDiffAt)).contDiffWithinAt

end S4Undecidability.Construction

end
