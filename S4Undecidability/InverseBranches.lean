module

public import S4Undecidability.SmoothFrame

/-!
# Countably many smooth inverse branches of an immersed circle tube

The same local homeomorphism may take different tube points to the same
ambient point. Use a countable subcover of its source by inverse charts.
In an angular lift, each sheet change has smooth phase and disk coordinate.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Perturb

open SmoothAtlas SmoothSurgery Collar Set Topology Filter
open scoped Manifold ContDiff Topology

variable {Y : Type} [TopologicalSpace Y] (f : Old → Y) (hl : IsLocalHomeomorph f)

include hl in
theorem branches : ∃ c : ℕ → OpenPartialHomeomorph Old Y,
    (∀ n, f = ⇑(c n)) ∧ ∀ z, ∃ n, z ∈ (c n).source := by
  choose e he hf using hl
  obtain ⟨s,hs,cover⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun z => (e z).source) (fun z => (e z).open_source.mem_nhds (he z))
  have mem (z : Old) : ∃ i ∈ s, z ∈ (e i).source :=
    by
      obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (cover.symm ▸ (mem_univ z))
      exact ⟨i,hi,hz⟩
  obtain ⟨i,hi,_⟩ := mem (Framed.Tubes.axis 0)
  obtain ⟨a,rfl⟩ := hs.exists_eq_range ⟨i,hi⟩
  refine ⟨fun n => e (a n),fun n => hf _,fun z => ?_⟩
  obtain ⟨_,⟨n,rfl⟩,hz⟩ := mem z
  exact ⟨n,hz⟩

/-- Only used inside the unit disk; the zero extension avoids a subtype
on the Euclidean source in dimension estimates. -/
def input (x : ℝ × Spheres.E 3) : Old :=
  ((x.1 : Solid.T), if h : ‖x.2‖ < 1 then ⟨x.2,mem_ball_zero_iff.mpr h⟩
    else ⟨0,Metric.mem_ball_self (by norm_num)⟩)

theorem input_disk (x : ℝ × Spheres.E 3) (hx : ‖x.2‖ < 1) : (input x).2.val = x.2 := by
  simp [input,hx]

private theorem disk_eq {x : ℝ × Spheres.E 3} (hx : ‖x.2‖ < 1) :
    (fun z => (input z).2.val) =ᶠ[𝓝 x] Prod.snd := by
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hx] with y hy
  exact input_disk y hy

theorem input_continuous (x : ℝ × Spheres.E 3) (hx : ‖x.2‖ < 1) : ContinuousAt input x := by
  apply ContinuousAt.prodMk
  · exact (show Continuous (fun z : ℝ × Spheres.E 3 => (z.1 : Solid.T)) by fun_prop).continuousAt
  · apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
    exact continuousAt_snd.congr_of_eventuallyEq (disk_eq hx)

private def reduce : E ≃L[ℝ] (ℝ × Spheres.E 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [E,Spheres.E,Module.finrank_prod])

private theorem input_plot (w : E) (hw : ‖(reduce w).2‖ < 1) : oldPlot (input ∘ reduce) w := by
  constructor
  · change ContDiffAt ℝ ∞ (fun z => FilledSpace.phase ((reduce z).1 : Solid.T)) w
    simp only [FilledSpace.phase_real]
    have h : ContDiffAt ℝ ∞ (fun z => (↑(2 * Real.pi * (reduce z).1) : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w
        (contDiffAt_const.mul reduce.contDiff.contDiffAt.fst)
    exact (h.mul contDiffAt_const).cexp
  · exact reduce.contDiff.contDiffAt.snd.congr_of_eventuallyEq
      ((disk_eq hw).comp_tendsto reduce.continuous.continuousAt)

variable [ChartedSpace E Y]

include hl in
theorem branch_smooth (hc : Compatible f) (c : OpenPartialHomeomorph Old Y) (he : f = ⇑c)
    (x : ℝ × Spheres.E 3) (hx : ‖x.2‖ < 1) (hm : f (input x) ∈ c.target) :
    ContDiffAt ℝ ∞ (fun t => FilledSpace.phase (c.symm (f (input t))).1) x ∧
    ContDiffAt ℝ ∞ (fun t => (c.symm (f (input t))).2.val) x := by
  let w := reduce.symm x
  have hw : reduce w = x := reduce.apply_symm_apply x
  have small : ‖(reduce w).2‖ < 1 := by rwa [hw]
  let g := f ∘ input ∘ reduce
  have hi := (input_continuous _ small).comp reduce.continuous.continuousAt
  have hg : ContinuousAt g w := hl.continuous.continuousAt.comp hi
  have ht : g w ∈ c.target := by change f (input (reduce w)) ∈ _; rwa [hw]
  have hu : ContinuousAt (c.symm ∘ g) w := (c.symm.continuousAt ht).comp hg
  have eq : f ∘ c.symm ∘ g =ᶠ[𝓝 w] g := by
    filter_upwards [hg (c.open_target.mem_nhds ht)] with t h
    exact (congrFun he _).trans (c.right_inv h)
  have hp : plot g w := (hc _ w hi).mp (input_plot w small)
  have h := (hc (c.symm ∘ g) w hu).mpr (hp.congr_of_eventuallyEq eq)
  have a := h.1.comp (f := fun t => reduce.symm t) x reduce.symm.contDiff.contDiffAt
  have b := h.2.comp (f := fun t => reduce.symm t) x reduce.symm.contDiff.contDiffAt
  have eqg (t) : g (reduce.symm t) = f (input t) := by
    change f (input (reduce (reduce.symm t))) = _
    rw [reduce.apply_symm_apply]
  simpa only [Function.comp_def,eqg] using And.intro a b

end S4Undecidability.Perturb

end
