module

public import S4Undecidability.PlotStar
public import S4Undecidability.SmallCharts
public import S4Undecidability.SurgeryPolar

/-!
# Smooth plots on the replacement piece B² × S²

Use ambient coordinates for both factors. A stereographic chart on S²
and a smooth parametrization of the open disk give the required local
parametrizations by the entire four-dimensional model space.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Collar Topology Set Filter
open scoped ContDiff Topology RealInnerProductSpace

def newPlot (v : E → New) (x : E) : Prop :=
  ContDiffAt ℝ ∞ (fun t => (v t).1.val) x ∧ ContDiffAt ℝ ∞ (fun t => (v t).2.val) x

private theorem disk_plot (u : E → Spheres.E 2) (x : E) :
    ContDiffAt ℝ ∞ (fun t => (Homeomorph.unitBall (u t)).val) x ↔ ContDiffAt ℝ ∞ u x := by
  constructor
  · intro h
    let v := fun t => (Homeomorph.unitBall (u t)).val
    have hu : ContDiffAt ℝ ∞ OpenPartialHomeomorph.univUnitBall.symm (v x) :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds (Homeomorph.unitBall (u x)).property)
    have eq : OpenPartialHomeomorph.univUnitBall.symm ∘ v = u :=
      funext fun t => Homeomorph.unitBall.symm_apply_apply (u t)
    rw [← eq]
    exact hu.comp x h
  · exact fun h => Homeomorph.contDiff_unitBall.contDiffAt.comp x h

local instance three : Fact (Module.finrank ℝ (Spheres.E (2 + 1)) = 2 + 1) := ⟨by simp [Spheres.E]⟩

private theorem sphere_plot (p : Spheres.Sphere 2) (u : E → Spheres.E 2) (x : E) :
    ContDiffAt ℝ ∞ (fun t => ((stereographic' 2 p).symm (u t)).val) x ↔
      ContDiffAt ℝ ∞ u x := by
  let c := stereographic' 2 p
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere p)).repr
  constructor
  · intro h
    let v := fun t => (c.symm (u t)).val
    have hm (t) : u t ∈ c.target := by simp [c]
    have hn : innerSL ℝ p.val (v x) ≠ 1 := by
      intro he
      have eq : p = c.symm (u x) := (sphere_ext_iff _ _).mpr he
      have ht := c.map_target (hm x)
      rw [show c.source = {p}ᶜ from stereographic'_source p] at ht
      exact ht eq.symm
    have hd : ContDiffAt ℝ ∞ (stereoToFun p.val) (v x) :=
      contDiffOn_stereoToFun.contDiffAt
        ((isOpen_ne_fun (innerSL ℝ p.val).continuous continuous_const).mem_nhds hn)
    have eq : e ∘ stereoToFun p.val ∘ v = u := funext fun t => c.right_inv (hm t)
    rw [← eq]
    exact e.contDiff.contDiffAt.comp x (hd.comp x h)
  · intro h
    have hs := (contDiff_stereoInvFunAux (m := ∞) (v := p.val) |>.comp
      (ℝ ∙ p.val)ᗮ.subtypeL.contDiff).comp e.symm.contDiff
    exact hs.contDiffAt.comp x h

private def split : E ≃L[ℝ] (Spheres.E 2 × Spheres.E 2) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Spheres.E])

theorem regular_new : Regular newPlot := by
  constructor
  · intro g h x e hg
    exact ⟨hg.1.congr_of_eventuallyEq (e.symm.mono fun _ eq => congrArg (fun y : New => y.1.val) eq),
      hg.2.congr_of_eventuallyEq (e.symm.mono fun _ eq => congrArg (fun y : New => y.2.val) eq)⟩
  · rintro ⟨a,b⟩
    let c := stereographic' 2 (-b)
    let f : E → New := Prod.map Homeomorph.unitBall c.symm ∘ split
    have h : IsOpenEmbedding f :=
      (Homeomorph.unitBall.isOpenEmbedding.prodMap
        (c.symm.isOpenEmbedding (by change c.target = univ; simp [c]))).comp
          split.toHomeomorph.isOpenEmbedding
    refine ⟨⟨f,h,?_⟩,split.symm (Homeomorph.unitBall.symm a,c b),?_⟩
    · intro u x _
      let v := split ∘ u
      change ContDiffAt ℝ ∞ u x ↔
        ContDiffAt ℝ ∞ (fun t => (Homeomorph.unitBall ((v t).1)).val) x ∧
        ContDiffAt ℝ ∞ (fun t => (c.symm ((v t).2)).val) x
      rw [disk_plot (fun t => (v t).1), sphere_plot (-b) (fun t => (v t).2)]
      constructor
      · intro hu
        have hv := split.contDiff.contDiffAt.comp x hu
        exact ⟨hv.fst,hv.snd⟩
      · rintro ⟨hl,hr⟩
        have eq : split.symm ∘ v = u := funext fun t => split.symm_apply_apply (u t)
        rw [← eq]
        exact split.symm.contDiff.contDiffAt.comp x (hl.prodMk hr)
    · have hb : b ∈ c.source := by simpa [c] using ne_neg_of_mem_unit_sphere ℝ b
      change Prod.map Homeomorph.unitBall c.symm (split (split.symm _)) = _
      rw [split.apply_symm_apply]
      exact Prod.ext (Homeomorph.unitBall.apply_symm_apply a) (c.left_inv hb)

end S4Undecidability.SmoothSurgery

end
