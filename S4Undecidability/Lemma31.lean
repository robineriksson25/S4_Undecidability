module

public import S4Undecidability.CompactFilling
public import S4Undecidability.SeparatedFilling
public import S4Undecidability.SmoothOverlap
public import S4Undecidability.FillingVertex
public import S4Undecidability.PerfectDuality
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Peng, Lemma 3.1

The witness is the same glued space for smoothness, orientation, integral
singular homology and all assertions about the distinguished elements of π₁.
The orientation is a chosen integral fundamental class generating every
local top homology group. No classification or triangulation is used.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability

open OAI.AlgebraicTopology AugmentedSingular AugmentedSingular.LocalHomology
open FilledSpace Attaching TopologicalSpace Topology Set
open scoped Manifold ContDiff

/-- Specialization of the atlas argument of OAI AugmentedSingular.FourManifold
(Apache 2.0), using the actual boundaryless chart rather than an extended chart. -/
theorem euclideanAtlas₃ (X : Type) [TopologicalSpace X] [ChartedSpace Model₃ X] :
    EuclideanAtlas X 3 := by
  intro x
  let L := chartAt Model₃ x
  have hx : x ∈ L.source := mem_chart_source _ _
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp (L.open_target.mem_nhds (L.map_source hx))
  let B := L x
  let P := (OpenPartialHomeomorph.univBall B r).trans L.symm
  have G : P.source = univ := eq_univ_of_forall (fun y =>
    ⟨by simp, t ((OpenPartialHomeomorph.univBall_target B hr) ▸
      ((OpenPartialHomeomorph.univBall B r).map_source (by simp)))⟩)
  let l : (Fin 3 → ℝ) ≃L[ℝ] Model₃ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [dimension]; simp)
  have W : IsOpenEmbedding (P ∘ l) := (P.isOpenEmbedding G).comp l.toHomeomorph.isOpenEmbedding
  refine ⟨⟨P ∘ l, W.continuous⟩, W, 0, ?_⟩
  change L.symm (OpenPartialHomeomorph.univBall B r (l 0)) = x
  rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, L.left_inv hx]

/-- A global fundamental class, with the local generator property stated
using the canonical restriction to H₃(X, X ∖ {x}; ℤ). -/
structure Orientation₃ (X : Type) [TopologicalSpace X] where
  fundamental : ℤ ≃ₗ[ℤ] homology ℤ X 3
  localGenerator (x : X) : Function.Bijective (fun n : ℤ =>
    (awayFrom ℤ {x}).quotientMap.homologyMap 4 (fundamental n))

def Monodromy.OrientedHomologySphere.chooseOrientation {X : Type} [TopologicalSpace X]
    (h : Monodromy.OrientedHomologySphere X) : Orientation₃ X where
  fundamental := h.three.some.symm
  localGenerator x := (h.orientation x).comp h.three.some.symm.bijective

/-- The entire conclusion, on a pointed smooth, closed three-manifold. -/
structure Lemma31Witness (q : ℕ) where
  Y : Type
  [topology : TopologicalSpace Y]
  [charts : ChartedSpace Model₃ Y]
  smooth : IsManifold 𝓘(ℝ, Model₃) ∞ Y
  hausdorff : T2Space Y
  secondCountable : SecondCountableTopology Y
  compact : CompactSpace Y
  connected : PathConnectedSpace Y
  integral : Monodromy.OrientedHomologySphere Y
  orientation : Orientation₃ Y
  point : Y
  group : Vertex q (FundamentalGroup Y point)

namespace FilledSpace

theorem homologySphere {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q) :
    Monodromy.OrientedHomologySphere (Space (filling prime hq)) := by
  let m := filling prime hq
  let := compact m
  let := hausdorff m
  let := connected m
  let := manifoldCharts m
  exact Monodromy.sphere _ (perfect prime hq) (euclideanAtlas₃ (Space m))

def witness {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q) : Lemma31Witness q where
  Y := Space (filling prime hq)
  topology := inferInstance
  charts := manifoldCharts _
  smooth := smoothManifold _
  hausdorff := hausdorff _
  secondCountable := secondCountable _
  compact := compact _
  connected := connected _
  integral := homologySphere prime hq
  orientation := (homologySphere prime hq).chooseOrientation
  point := (cover (filling prime hq)).basepoint
  group := vertex prime hq

end FilledSpace

/-- Peng, Lemma 3.1, including (3.1) and the assertion about every image. -/
theorem lemma_3_1 (q : ℕ) (prime : q.Prime) (hq : 7 ≤ q) : Nonempty (Lemma31Witness q) :=
  ⟨FilledSpace.witness prime hq⟩

end S4Undecidability

end
