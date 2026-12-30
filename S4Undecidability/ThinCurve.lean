module

public import S4Undecidability.SmallCharts
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Escape from smooth curves in a transverse disk

A countable union of one-dimensional images cannot fill any ball in ℝ³.
The domains may be disconnected, as occurs when taking preimages of charts.
-/

public section

namespace S4Undecidability.SmoothSurgery

open Set Metric
open scoped ContDiff ENNReal

theorem thin_curve {s : Set ℝ} {f : ℝ → Spheres.E 3}
    (hs : ∀ t ∈ s, ContDiffAt ℝ ∞ f t) : dimH (f '' s) ≤ 1 := by
  have hd : DifferentiableOn ℝ f s :=
    fun t ht => ((hs t ht).differentiableAt (by simp)).differentiableWithinAt
  exact hd.dimH_image_le.trans ((dimH_mono (subset_univ s)).trans_eq Real.dimH_univ)

theorem dense_escape {I : Type} [Countable I] (s : I → Set ℝ) (f : I → ℝ → Spheres.E 3)
    (hs : ∀ i t, t ∈ s i → ContDiffAt ℝ ∞ (f i) t) :
    Dense (⋃ i, f i '' s i)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  exact lt_of_le_of_lt (iSup_le (fun i => thin_curve (hs i))) (by norm_num [Spheres.E])

theorem escape {I : Type} [Finite I] (s : I → Set ℝ) (f : I → ℝ → Spheres.E 3)
    (_ho : ∀ i, IsOpen (s i)) (hs : ∀ i t, t ∈ s i → ContDiffAt ℝ ∞ (f i) t) :
    ∃ v : Spheres.E 3, ‖v‖ < 1/2 ∧ ∀ i t, t ∈ s i → f i t ≠ v := by
  obtain ⟨v,avoid,hv⟩ := (dense_escape s f hs).exists_mem_open
    (show IsOpen (ball (0 : Spheres.E 3) (1/2)) from isOpen_ball)
    ⟨0,mem_ball_self (by norm_num)⟩
  exact ⟨v,mem_ball_zero_iff.mp hv,fun i t ht h => avoid (mem_iUnion.mpr ⟨i,t,ht,h⟩)⟩

end S4Undecidability.SmoothSurgery
