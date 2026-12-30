module

public import S4Undecidability.SmoothFrame
public import S4Undecidability.ThinCurve

/-!
# Separating two phases by a nine-parameter perturbation

Prescribing two shifts at distinct phases determines two of the three
vector coefficients. The remaining free coefficient and a point of the
tube give seven parameters, fewer than the nine of the full family.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Perturb

open Set Metric
open scoped ContDiff ENNReal

abbrev V := Spheres.E 3
abbrev Params := V × V × V
abbrev Source := (ℝ × V) × V

def shift (p : Params) (c : ℂ) : V := p.1 + c.re • p.2.1 + c.im • p.2.2

/-- Solve using the real coordinate when true and the imaginary one otherwise. -/
def solve (b : Bool) (x y : ℂ) (v w extra : V) : Params :=
  if b then
    let a := (x.re - y.re)⁻¹ • (v - w - (x.im - y.im) • extra)
    (v - x.im • extra - x.re • a, a, extra)
  else
    let a := (x.im - y.im)⁻¹ • (v - w - (x.re - y.re) • extra)
    (v - x.im • a - x.re • extra, extra, a)

theorem recover (p : Params) (x y : ℂ) (ne : x ≠ y) :
    ∃ b e, solve b x y (shift p x) (shift p y) e = p ∧
      (if b then x.re ≠ y.re else x.im ≠ y.im) := by
  by_cases h : x.re = y.re
  · have hi : x.im ≠ y.im := fun e => ne (Complex.ext h e)
    refine ⟨false,p.2.1,?_,hi⟩
    have d : shift p x - shift p y - (x.re - y.re) • p.2.1 = (x.im - y.im) • p.2.2 := by
      rw [shift,shift,sub_smul,sub_smul]; abel
    simp only [solve, Bool.false_eq_true, ↓reduceIte, d, inv_smul_smul₀ (sub_ne_zero.mpr hi)]
    simp [shift]
  · refine ⟨true,p.2.2,?_,h⟩
    have d : shift p x - shift p y - (x.im - y.im) • p.2.2 = (x.re - y.re) • p.2.1 := by
      rw [shift,shift,sub_smul,sub_smul]; abel
    simp only [solve, ↓reduceIte, d, inv_smul_smul₀ (sub_ne_zero.mpr h)]
    simp [shift]

theorem smooth_solve (b : Bool) {x y : Source → ℂ} {v w extra : Source → V} {t : Source}
    (hx : ContDiffAt ℝ ∞ x t) (hy : ContDiffAt ℝ ∞ y t)
    (hv : ContDiffAt ℝ ∞ v t) (hw : ContDiffAt ℝ ∞ w t) (he : ContDiffAt ℝ ∞ extra t)
    (ne : if b then (x t).re ≠ (y t).re else (x t).im ≠ (y t).im) :
    ContDiffAt ℝ ∞ (fun z => solve b (x z) (y z) (v z) (w z) (extra z)) t := by
  have xr := Complex.reCLM.contDiff.contDiffAt.comp t hx
  have yr := Complex.reCLM.contDiff.contDiffAt.comp t hy
  have xi := Complex.imCLM.contDiff.contDiffAt.comp t hx
  have yi := Complex.imCLM.contDiff.contDiffAt.comp t hy
  cases b
  · have a := ((xi.sub yi).inv (sub_ne_zero.mpr ne)).smul
      ((hv.sub hw).sub ((xr.sub yr).smul he))
    exact ((hv.sub (xi.smul a)).sub (xr.smul he)).prodMk (he.prodMk a)
  · have a := ((xr.sub yr).inv (sub_ne_zero.mpr ne)).smul
      ((hv.sub hw).sub ((xi.sub yi).smul he))
    exact ((hv.sub (xi.smul he)).sub (xr.smul a)).prodMk (a.prodMk he)

theorem escape {I : Type} [Countable I] (s : I → Set Source) (f : I → Source → Params)
    (hs : ∀ i t, t ∈ s i → ContDiffAt ℝ ∞ (f i) t) :
    ∃ p : Params, ‖p‖ < 1/8 ∧ ∀ i t, t ∈ s i → f i t ≠ p := by
  have bound (i : I) : dimH (f i '' s i) ≤ 7 := by
    have hd : DifferentiableOn ℝ (f i) (s i) :=
      fun t ht => ((hs i t ht).differentiableAt (by simp)).differentiableWithinAt
    refine hd.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
    rw [Real.dimH_univ_eq_finrank]
    norm_num [Source,V,Spheres.E, Module.finrank_prod]
  have dense : Dense (⋃ i, f i '' s i)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_iUnion]
    exact lt_of_le_of_lt (iSup_le bound) (by norm_num [Params,V,Spheres.E,Module.finrank_prod])
  obtain ⟨p,hp,h⟩ := dense.exists_mem_open
    (show IsOpen (ball (0 : Params) (1/8)) from isOpen_ball) ⟨0,mem_ball_self (by norm_num)⟩
  exact ⟨p,mem_ball_zero_iff.mp h,fun i t ht he => hp (mem_iUnion.mpr ⟨i,t,ht,he⟩)⟩

end S4Undecidability.Perturb

end
