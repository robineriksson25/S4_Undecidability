module

public import S4Undecidability.PlotCharts
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth parametrizations with arbitrarily small image -/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothAtlas

open Set Topology Filter OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

variable {X : Type} [TopologicalSpace X] [ChartedSpace E X]

def plot (u : E → X) (x : E) := ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ u x

def onOpen (U : Set X) (u : E → U) (x : E) := plot (Subtype.val ∘ u) x

variable [IsManifold 𝓘(ℝ,E) ∞ X]

theorem within_open {U : Set X} (ho : IsOpen U) (y : X) (hy : y ∈ U) :
    ∃ p : Param (plot (X := X)), p.f 0 = y ∧ range p.f ⊆ U := by
  let c := chartAt E y
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X := IsManifold.chart_mem_maximalAtlas y
  have h : y ∈ c.source := mem_chart_source _ _
  have mem := c.map_source h
  have nb : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c y) :=
    inter_mem (c.open_target.mem_nhds mem)
      (c.symm.continuousAt mem (ho.mem_nhds (by rw [c.left_inv h]; exact hy)))
  obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp nb
  let a := univBall (c y) r
  have small (z) : a z ∈ Metric.ball (c y) r :=
    (univBall_target (c y) hr) ▸ (a.map_source (show z ∈ a.source by simp [a]))
  have inside (z) := (incl (small z)).1
  let f := c.symm ∘ a
  have emb : IsOpenEmbedding f := (a.trans c.symm).isOpenEmbedding
    (eq_univ_of_forall fun z => ⟨by simp [a],inside z⟩)
  have left (z) : c (f z) = a z := c.right_inv (inside z)
  refine ⟨⟨f,emb,?_⟩,?_,?_⟩
  · intro u x _
    constructor
    · intro hu
      have ha : ContDiffAt ℝ ∞ (a ∘ u) x := contDiff_univBall.contDiffAt.comp x hu
      have hs := (contMDiffAt_symm_of_mem_maximalAtlas hc (inside (u x))).comp x ha.contMDiffAt
      exact hs
    · intro hf
      have he := (contMDiffAt_of_mem_maximalAtlas hc (c.map_target (inside (u x)))).comp x hf
      have hd : ContDiffAt ℝ ∞ (a.symm ∘ c ∘ f ∘ u) x :=
        (contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds
          (show c (f (u x)) ∈ Metric.ball (c y) r by rw [left]; exact small _))).comp x he.contDiffAt
      have eq : a.symm ∘ c ∘ f ∘ u = u := by
        funext z
        change a.symm (c (f (u z))) = _
        rw [left,a.left_inv (by simp [a])]
      rwa [eq] at hd
  · change c.symm (univBall (c y) r 0) = y
    rw [univBall_apply_zero,c.left_inv h]
  · rintro _ ⟨z,rfl⟩
    exact (incl (small z)).2

def choose (y : X) : Param (plot (X := X)) :=
  (within_open isOpen_univ y (mem_univ _)).choose

theorem cover_open {U : Set X} (ho : IsOpen U) (y : U) :
    ∃ p : Param (onOpen U), y ∈ range p.f := by
  obtain ⟨p,hp,hs⟩ := within_open ho y y.property
  let f := fun z => (⟨p.f z,hs (mem_range_self z)⟩ : U)
  exact ⟨⟨f,(ho.isOpenEmbedding_subtypeVal.of_comp_iff f).mp p.embedding,p.smooth⟩,
    0,Subtype.ext hp⟩

end S4Undecidability.SmoothAtlas

end
