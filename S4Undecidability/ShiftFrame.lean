module

public import S4Undecidability.SmoothFrame

/-!
# Parallel copies of a smoothly framed circle

Translate the axis by a vector of norm less than one half and shrink
the transverse ball by one half. This preserves smoothness in both
directions and does not change the free homotopy class.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Collar Framed Topology
open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] (f : Old → Y) (hf : IsOpenEmbedding f)
  (v : Spheres.E 3) (hv : ‖v‖ < 1/2)

/-- The shifted core with its original angular parametrization. -/
def parallel : C(Solid.T,Y) :=
  ⟨fun t => f (t,⟨v,mem_ball_zero_iff.mpr (hv.trans (by norm_num))⟩),
   hf.continuous.comp (continuous_id.prodMk continuous_const)⟩

private def shift (p : Ball 3) : Ball 3 :=
  ⟨v + (1/2 : ℝ) • p.val, mem_ball_zero_iff.mpr (by
    apply (norm_add_le ..).trans_lt
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith [mem_ball_zero_iff.mp p.property])⟩

private theorem shift_open : IsOpenEmbedding (shift v hv) := by
  have h : IsOpenEmbedding (Subtype.val : Ball 3 → Spheres.E 3) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  exact (h.of_comp_iff _).mp ((Homeomorph.addLeft v).isOpenEmbedding.comp
    ((Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).isOpenEmbedding.comp h))

theorem parallel_frame [ChartedSpace E Y] (hc : Compatible f) (v : Spheres.E 3)
    (hv : ‖v‖ < 1/2) : HasSmoothFrame (parallel f hf v hv) := by
  let g := Prod.map (id : Solid.T → Solid.T) (shift v hv)
  have hg : IsOpenEmbedding g := (Homeomorph.refl Solid.T).isOpenEmbedding.prodMap (shift_open v hv)
  refine ⟨f ∘ g,hf.comp hg,?_,?_⟩
  · intro u x hu
    refine Iff.trans ?_ (hc (g ∘ u) x (hg.continuous.continuousAt.comp hu))
    unfold oldPlot
    apply and_congr_right
    intro _
    change _ ↔ ContDiffAt ℝ ∞ (fun t => v + (1/2 : ℝ) • (u t).2.val) x
    constructor
    · exact fun h => contDiffAt_const.add ((contDiffAt_const (c := (1/2 : ℝ))).smul h)
    · intro h
      have hh := (contDiffAt_const (c := (1/2 : ℝ)⁻¹)).smul (h.sub (contDiffAt_const (c := v)))
      change ContDiffAt ℝ ∞ (fun t => (1/2 : ℝ)⁻¹ • (v + (1/2 : ℝ) • (u t).2.val - v)) x at hh
      simpa only [add_sub_cancel_left, inv_smul_smul₀ (by norm_num : (1/2 : ℝ) ≠ 0)] using hh
  · intro t
    apply congrArg f
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change v + (1/2 : ℝ) • (0 : Spheres.E 3) = v
    rw [smul_zero,add_zero]

theorem parallel_homotopic (c : C(Solid.T,Y)) (he : ∀ t, f (Tubes.axis t) = c t) :
    c.Homotopic (parallel f hf v hv) := by
  let := ball_contractible 3
  let p := PathConnectedSpace.somePath (Tubes.axis 0).2
    (⟨v,mem_ball_zero_iff.mpr (hv.trans (by norm_num))⟩ : Ball 3)
  exact ⟨{
    toFun := fun q => f (q.2,p q.1)
    continuous_toFun := hf.continuous.comp (continuous_snd.prodMk (p.continuous.comp continuous_fst))
    map_zero_left := fun t => by dsimp; rw [p.source]; exact he t
    map_one_left := fun t => by dsimp; rw [p.target]; rfl }⟩

end S4Undecidability.SmoothSurgery

end
