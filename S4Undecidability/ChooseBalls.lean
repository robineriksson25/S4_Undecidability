module

public import S4Undecidability.BallCaps
public import S4Undecidability.SmallCharts
public import S4Undecidability.ProductSmooth
import Mathlib.Tactic.Linarith

/-!
# Disjoint coordinate balls for the sixfold connected sum

A single Euclidean chart suffices for all six balls on the central sphere.
Each product contributing an arm needs just one ball.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SumGeometry

open Topology Set Construction

def offset (i : ℕ) : Spheres.E 4 := EuclideanSpace.single 0 (3 * i)

theorem separated {i j : ℕ} (h : i ≠ j) : 2 < dist (offset i) (offset j) := by
  rw [offset, offset, PiLp.dist_single_same, Real.dist_eq]
  rcases lt_or_gt_of_ne h with h | h
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [neg_le_abs ((3 : ℝ)*i-3*j)]
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [le_abs_self ((3 : ℝ)*i-3*j)]

def arrange {I X : Type} [TopologicalSpace X] (label : I ↪ ℕ)
    (f : Spheres.E 4 → X) (hf : IsOpenEmbedding f) : Balls I X where
  ball i x := f (offset (label i) + x.val)
  embedding i := hf.comp ((Homeomorph.addLeft (offset (label i))).isOpenEmbedding.comp
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
  apart := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have eq : offset (label j) + y.val = offset (label i) + x.val := hf.injective e
    have hx : dist (offset (label i) + x.val) (offset (label i)) < 1 := by
      simpa using (mem_ball_zero_iff.mp x.property)
    have hy : dist (offset (label i) + x.val) (offset (label j)) < 1 := by
      rw [← eq]
      simpa using (mem_ball_zero_iff.mp y.property)
    exact (separated (label.injective.ne h)).not_ge
      ((dist_triangle_left _ _ _).trans (by linarith))

open SmoothAtlas
open scoped Manifold ContDiff

def Compatible {I X : Type} [TopologicalSpace X] [ChartedSpace E X] (a : Balls I X) : Prop :=
  ∀ i (u : E → Collar.Ball 4) x, ContinuousAt u x →
    (ContDiffAt ℝ ∞ (Subtype.val ∘ u) x ↔ plot (a.ball i ∘ u) x)

theorem compatible_balls {I X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (label : I ↪ ℕ) (p : Param (plot (X := X))) :
    Compatible (arrange label p.f p.embedding) := by
  intro i u x h
  let c := offset (label i)
  have hc : ContinuousAt (fun z => c + (u z).val) x :=
    continuousAt_const.add (continuous_subtypeVal.continuousAt.comp h)
  refine Iff.trans ?_ (p.smooth _ _ hc)
  constructor
  · intro hu
    exact contDiffAt_const.add hu
  · intro hu
    simpa only [c, add_sub_cancel_left, Function.comp_def] using hu.sub (contDiffAt_const (c := c))

def central : Balls Six.Idx Certificate.Sphere4 := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  let label : Six.Idx ↪ ℕ := (Fintype.equivFin Six.Idx).toEmbedding.trans Fin.valEmbedding
  let p : Spheres.Sphere 4 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let c := SmoothAtlas.choose p
  exact arrange label c.f c.embedding

theorem central_compatible : Compatible central := compatible_balls _ _

local instance armCharts (i : Six.Idx) : ChartedSpace E (Solid.T × Summand₃ i) :=
  productCharts i

def arms (i : Six.Idx) : Balls Unit (Solid.T × Summand₃ i) := by
  let _ := product_smooth i
  let label : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let x : Solid.T × Summand₃ i := (0,(FilledSpace.cover (matrices i)).basepoint)
  let c := SmoothAtlas.choose x
  exact arrange label c.f c.embedding

theorem arms_compatible (i : Six.Idx) : Compatible (arms i) := compatible_balls _ _

end S4Undecidability.SumGeometry

end
