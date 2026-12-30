module

public import S4Undecidability.PerturbParameters
public import S4Undecidability.LocalFrame
import Mathlib.Tactic.Linarith

/-!
# Framing a perturbed embedded graph

A smooth displacement of the zero section in a locally framed loop gives
another locally framed loop by a fiberwise shear. Once its axis is injective,
compactness supplies a genuine product tube.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Perturb

open SmoothAtlas Collar Framed SmoothSurgery Topology Set
open scoped Manifold ContDiff

private theorem phase_continuous : Continuous FilledSpace.phase := by
  unfold FilledSpace.phase
  fun_prop

variable (p : Params) (hp : ‖p‖ < 1/8)

theorem small (p : Params) (hp : ‖p‖ < 1/8) (t : Solid.T) :
    ‖shift p (FilledSpace.phase t)‖ < 1/2 := by
  let z := FilledSpace.phase t
  have hr : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq (FilledSpace.phase_norm t)
  have hi : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq (FilledSpace.phase_norm t)
  rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at hp
  change ‖p.1 + z.re • p.2.1 + z.im • p.2.2‖ < _
  apply (norm_add_le ..).trans_lt
  apply (add_le_add_left (norm_add_le ..) _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have r := mul_le_of_le_one_left (norm_nonneg p.2.1) hr
  have i := mul_le_of_le_one_left (norm_nonneg p.2.2) hi
  linarith [hp.1,hp.2.1,hp.2.2]

private theorem continuous_shift : Continuous (fun t => shift p (FilledSpace.phase t)) := by
  have := phase_continuous
  unfold shift
  fun_prop

def graph (t : Solid.T) : Old :=
  (t,⟨shift p (FilledSpace.phase t),mem_ball_zero_iff.mpr ((small p hp t).trans (by norm_num))⟩)

theorem graph_continuous : Continuous (graph p hp) :=
  continuous_id.prodMk ((continuous_shift p).subtype_mk _)

private def tilt (q : Old) : Old :=
  (q.1, ⟨shift p (FilledSpace.phase q.1) + (1/2 : ℝ) • q.2.val,mem_ball_zero_iff.mpr (by
    apply (norm_add_le ..).trans_lt
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith [small p hp q.1, mem_ball_zero_iff.mp q.2.property])⟩)

private def shear : (Solid.T × V) ≃ₜ (Solid.T × V) where
  toFun q := (q.1,shift p (FilledSpace.phase q.1) + q.2)
  invFun q := (q.1,q.2 - shift p (FilledSpace.phase q.1))
  left_inv _ := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel _ _)
  continuous_toFun := continuous_fst.prodMk (((continuous_shift p).comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub ((continuous_shift p).comp continuous_fst))

private theorem tilt_open : IsOpenEmbedding (tilt p hp) := by
  have he : IsOpenEmbedding (Prod.map (id : Solid.T → Solid.T) (Subtype.val : Ball 3 → V)) :=
    (Homeomorph.refl Solid.T).isOpenEmbedding.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  apply (he.of_comp_iff _).mp
  have h := (Homeomorph.refl Solid.T).isOpenEmbedding.prodMap
    (shrink_open (1/2) (by norm_num) (by norm_num))
  exact (shear p).isOpenEmbedding.comp (he.comp h)

private theorem tilt_axis (t : Solid.T) : tilt p hp (Tubes.axis t) = graph p hp t := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change shift p (FilledSpace.phase t) + (1/2 : ℝ) • (0 : V) = _
  rw [smul_zero,add_zero]
  rfl

private theorem tilt_smooth (u : E → Old) (x : E) :
    oldPlot u x ↔ oldPlot (tilt p hp ∘ u) x := by
  unfold oldPlot
  apply and_congr_right
  intro ha
  have hs : ContDiffAt ℝ ∞ (fun t => shift p (FilledSpace.phase (u t).1)) x := by
    have hr := Complex.reCLM.contDiff.contDiffAt.comp x ha
    have hi := Complex.imCLM.contDiff.contDiffAt.comp x ha
    exact (contDiffAt_const.add (hr.smul contDiffAt_const)).add (hi.smul contDiffAt_const)
  change _ ↔ ContDiffAt ℝ ∞ (fun t => shift p (FilledSpace.phase (u t).1) +
    (1/2 : ℝ) • (u t).2.val) x
  constructor
  · exact fun h => hs.add (h.const_smul _)
  · intro h
    have inv := (h.sub hs).const_smul (1/2 : ℝ)⁻¹
    simpa only [add_sub_cancel_left, inv_smul_smul₀ (by norm_num : (1/2 : ℝ) ≠ 0)] using inv

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]

theorem graph_frame (f : Old → Y) (hl : IsLocalHomeomorph f) (hc : Compatible f)
    (p : Params) (hp : ‖p‖ < 1/8) (inj : Function.Injective (f ∘ graph p hp))
    (c : C(Solid.T,Y)) (he : ∀ t, f (Tubes.axis t) = c t) :
    ∃ g, HasSmoothFrame g ∧ c.Homotopic g := by
  let g : C(Solid.T,Y) := ⟨f ∘ graph p hp,hl.continuous.comp (graph_continuous p hp)⟩
  refine ⟨g,LocalFrame.toFrame ⟨inj,f ∘ tilt p hp,univ,isOpen_univ,subset_univ _,?_,?_,?_⟩,?_⟩
  · intro t
    exact congrArg f (tilt_axis p hp t)
  · exact (hl.comp (tilt_open p hp).isLocalHomeomorph).isLocalHomeomorphOn
  · intro u x _ hu
    exact (tilt_smooth p hp u x).trans
      (hc _ x ((tilt_open p hp).continuous.continuousAt.comp hu))
  · let arc (q : unitInterval × Solid.T) : Ball 3 :=
      ⟨q.1.val • shift p (FilledSpace.phase q.2),mem_ball_zero_iff.mpr (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg q.1.property.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) q.1.property.2).trans_lt
          ((small p hp q.2).trans (by norm_num)))⟩
    have ha : Continuous arc :=
      (continuous_fst.subtypeVal.smul ((continuous_shift p).comp continuous_snd)).subtype_mk _
    refine ⟨{ toFun := fun q => f (q.2,arc q)
              continuous_toFun := hl.continuous.comp (continuous_snd.prodMk ha)
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro t
      rw [← he]
      exact congrArg f (Prod.ext rfl (Subtype.ext (zero_smul ℝ _)))
    · intro t
      exact congrArg f (Prod.ext rfl (Subtype.ext (one_smul ℝ _)))

end S4Undecidability.Perturb

end
