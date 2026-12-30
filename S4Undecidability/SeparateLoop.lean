module

public import S4Undecidability.InverseBranches
public import S4Undecidability.ShiftGraph
public import S4Undecidability.SmoothRealization

/-!
# Removing self-intersections from a locally framed loop

A point of the old tube and an inverse branch above its image specify
both preimages of a possible collision. Distinct angular coordinates
let us recover two vector coefficients of the perturbation, leaving
only one free. Thus each branch contributes a seven-dimensional image
in the nine-dimensional parameter space. A small parameter outside
their countable union gives an embedded axis.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Perturb

open SmoothAtlas SmoothSurgery Collar Framed FilledSpace Topology Set
open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]

private def first (t : Source) := phase (t.1.1 : Solid.T)

private theorem first_smooth (t : Source) : ContDiffAt ℝ ∞ first t := by
  change ContDiffAt ℝ ∞ (fun z : Source => phase (z.1.1 : Solid.T)) t
  simp only [phase_real]
  have h : ContDiffAt ℝ ∞ (fun p : Source => (↑(2 * Real.pi * p.1.1) : ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t (contDiffAt_const.mul contDiffAt_fst.fst)
  exact (h.mul contDiffAt_const).cexp

private theorem phase_injective : Function.Injective phase := by
  intro x y he
  exact (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).injective (Subtype.ext he)

variable (f : Old → Y) (hl : IsLocalHomeomorph f) (hc : Compatible f)

include hl hc in
theorem separate : ∃ (p : Params) (hp : ‖p‖ < 1/8), Function.Injective (f ∘ graph p hp) := by
  obtain ⟨c,he,cover⟩ := branches f hl
  let other (n : ℕ) (u : ℝ × V) := (c n).symm (f (input u))
  let second (n : ℕ) (t : Source) := phase (other n t.1).1
  let bad (j : ℕ × Bool) : Set Source := {t |
    ‖t.1.2‖ < 1 ∧ f (input t.1) ∈ (c j.1).target ∧
    (if j.2 then (first t).re ≠ (second j.1 t).re else (first t).im ≠ (second j.1 t).im)}
  let params (j : ℕ × Bool) (t : Source) :=
    solve j.2 (first t) (second j.1 t) t.1.2 (other j.1 t.1).2.val t.2
  have smooth (j : ℕ × Bool) (t : Source) (ht : t ∈ bad j) :
      ContDiffAt ℝ ∞ (params j) t := by
    obtain ⟨h₁,h₂⟩ := branch_smooth f hl hc (c j.1) (he j.1) t.1 ht.1 ht.2.1
    exact smooth_solve j.2 (first_smooth t) (h₁.comp t contDiffAt_fst)
      contDiffAt_fst.snd (h₂.comp t contDiffAt_fst) contDiffAt_snd ht.2.2
  obtain ⟨p,hp,avoid⟩ := Perturb.escape bad params smooth
  refine ⟨p,hp,?_⟩
  intro x y hxy
  change f (graph p hp x) = f (graph p hp y) at hxy
  by_contra ne
  obtain ⟨b,e,hs,hb⟩ := recover p (phase x) (phase y) (phase_injective.ne ne)
  obtain ⟨n,hn⟩ := cover (graph p hp y)
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective x
  let t : Source := ((r,shift p (phase x)),e)
  have ht : ‖t.1.2‖ < 1 := mem_ball_zero_iff.mp (graph p hp x).2.property
  have hi : input t.1 = graph p hp x := Prod.ext hr (Subtype.ext (input_disk t.1 ht))
  have hm : f (input t.1) ∈ (c n).target := by
    rw [hi,hxy,he n]
    exact (c n).map_source hn
  have ho : other n t.1 = graph p hp y := by
    unfold other
    rw [hi,hxy,he n,(c n).left_inv hn]
  have hfirst : first t = phase x := congrArg phase hr
  have hsecond : second n t = phase y := congrArg (fun z : Old => phase z.1) ho
  apply avoid (n,b) t
  · refine ⟨ht,hm,?_⟩
    change if b then (first t).re ≠ (second n t).re else (first t).im ≠ (second n t).im
    rwa [hfirst,hsecond]
  · change solve b (first t) (second n t) t.1.2 (other n t.1).2.val t.2 = p
    rw [hfirst,hsecond,ho]
    exact hs

/-- The tube is allowed to overlap itself, including on its core. -/
def Immersed (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y] : Prop :=
  ∀ c : C(Solid.T,Y), ∃ g, c.Homotopic g ∧ TubeGerm g

theorem individual [T2Space Y] (h : Immersed Y) : Individual Y := by
  intro c
  obtain ⟨g,hg,germ⟩ := h c
  obtain ⟨f,hl,hc,he⟩ := germ.extend
  obtain ⟨p,hp,inj⟩ := separate f hl hc
  obtain ⟨k,hk,hgk⟩ := graph_frame f hl hc p hp inj g he
  exact ⟨k,hk,hg.trans hgk⟩

theorem realize_codes
    (h : letI := Initial.smooth.choose; Immersed Initial.Space)
    {c : Family.Code} (hc : Certificate.SurgeryCode c) :
    ∃ d : Tubes Initial.Space, Output d.Space c := by
  let := Initial.smooth.choose
  exact SmoothSurgery.realize_codes (individual h) hc

end S4Undecidability.Perturb

end
