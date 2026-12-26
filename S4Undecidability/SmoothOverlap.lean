module

public import S4Undecidability.ChartOverlap
public import S4Undecidability.SmoothRadius
public import S4Undecidability.SmoothMatrix

/-! # Smooth coordinate changes in the filling atlas -/

@[expose] public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Pants Attaching Peripheral Plane Topology Set TopologicalSpace EndChart Oriented
open scoped Manifold ContDiff Topology
open Filter

def complexCoord (p : Model₃) := Complex.equivRealProdCLM.symm p.2

theorem disk_eq (z : Overlap) : Complex.equivRealProdCLM.symm (diskCoordinates (right z).2) =
    ((z.2.2.val : ℝ) : ℂ) * phase z.2.1 := by
  change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM
    (iso.symm (iso (z.2.2.val • phase z.2.1)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, iso.symm_apply_apply, Complex.real_smul]

theorem center_eq (m : MatrixData) (i : Port) (z : Overlap) :
    Complex.equivRealProdCLM.symm (left m i z).1.val - (Cuffs.center i : ℂ) =
      ((radialChart i z.2.2).val : ℂ) * phase (orient i (glue m (z.1,z.2.1)).1) := by
  have h (x : E) : Complex.equivRealProdCLM.symm x - (Cuffs.center i : ℂ) = Polar.vec i x := by
    apply Complex.ext <;> simp [Polar.vec, Complex.equivRealProdCLM_symm_apply]
  rw [h, ← Complex.real_smul]
  exact Polar.vec_polar i ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0))
    (orient i (glue m (z.1,z.2.1)).1),radialChart i z.2.2)

variable {x : Model₃} {f g : Model₃ → Model₃}

theorem smooth_iff (hf : ContinuousAt f x) :
    ContDiffAt ℝ ∞ f x ↔ ContDiffAt ℝ ∞ (fun p => phase ((f p).1 : T)) x ∧
      ContDiffAt ℝ ∞ (fun p => complexCoord (f p)) x := by
  constructor
  · intro h
    exact ⟨phase_smooth h.fst, Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x h.snd⟩
  · rintro ⟨ha,hb⟩
    have h := Complex.equivRealProdCLM.contDiff.contDiffAt.comp x hb
    simp only [Function.comp_def, complexCoord, ContinuousLinearEquiv.apply_symm_apply] at h
    exact (phase_lift hf.fst ha).prodMk h

theorem smooth_same (hg : ContinuousAt g x) (h : ∀ᶠ p in 𝓝 x, Same p (g p)) :
    ContDiffAt ℝ ∞ g x := by
  apply (smooth_iff hg).mpr
  obtain ⟨ha,hb⟩ := (smooth_iff (x := x) continuousAt_id).mp contDiffAt_id
  exact ⟨ha.congr_of_eventuallyEq (h.mono fun _ hp => congrArg phase hp.1.symm),
    hb.congr_of_eventuallyEq (h.mono fun _ hp => congrArg Complex.equivRealProdCLM.symm hp.2.symm)⟩

private theorem smooth_congr {u v : Model₃ → ℂ} (h : u =ᶠ[𝓝 x] v) :
    ContDiffAt ℝ ∞ u x ↔ ContDiffAt ℝ ∞ v x :=
  ⟨fun hu => hu.congr_of_eventuallyEq h.symm, fun hv => hv.congr_of_eventuallyEq h⟩

/-- Both charts detect the same smooth parameters on the collar:
two phases and the strictly positive open-disk radius. No global branch of
the angular coordinate or global continuous choice of lifts is used. -/
theorem smooth_mixed (m : Port → MatrixData) (i : Port)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ p in 𝓝 x, Mixed m i (f p) (g p)) :
    ContDiffAt ℝ ∞ f x ↔ ContDiffAt ℝ ∞ g x := by
  classical
  let z (p : Model₃) : Overlap :=
    if hp : Mixed m i (f p) (g p) then hp.choose else h.self_of_nhds.choose
  let u (p : Model₃) := (z p).1
  let v (p : Model₃) := (z p).2.1
  let r (p : Model₃) := (z p).2.2
  let w (p : Model₃) := glue (m i) (u p,v p)
  have hz : ∀ᶠ p in 𝓝 x, ((f p).1 : T) = (w p).2 ∧
      (f p).2 = (left (m i) i (z p)).1.val ∧ ((g p).1 : T) = u p ∧
      (g p).2 = diskCoordinates (right (z p)).2 := by
    filter_upwards [h] with p hp
    dsimp only [w,u,v,z]
    rw [dite_eq_left hp]
    exact hp.choose_spec
  have a : (fun p => phase ((f p).1 : T)) =ᶠ[𝓝 x] (fun p => phase (w p).2) :=
    hz.mono fun _ hp => congrArg phase hp.1
  have b : (fun p => complexCoord (f p) - (Cuffs.center i : ℂ)) =ᶠ[𝓝 x]
      (fun p => ((radialChart i (r p)).val : ℂ) * phase (orient i (w p).1)) := by
    filter_upwards [hz] with p hp
    rw [complexCoord,hp.2.1]
    exact center_eq _ _ _
  have c : (fun p => phase ((g p).1 : T)) =ᶠ[𝓝 x] (fun p => phase (u p)) :=
    hz.mono fun _ hp => congrArg phase hp.2.2.1
  have d : (fun p => complexCoord (g p)) =ᶠ[𝓝 x] (fun p => ((r p).val : ℂ) * phase (v p)) := by
    filter_upwards [hz] with p hp
    rw [complexCoord,hp.2.2.2]
    exact disk_eq _
  have shift : ContDiffAt ℝ ∞ (fun p => complexCoord (f p)) x ↔
      ContDiffAt ℝ ∞ (fun p => complexCoord (f p) - (Cuffs.center i : ℂ)) x :=
    ⟨fun hs => hs.sub contDiffAt_const, fun hs => by
      simpa only [sub_add_cancel] using hs.add (contDiffAt_const (c := (Cuffs.center i : ℂ)))⟩
  rw [smooth_iff hf, smooth_iff hg, smooth_congr a, shift, smooth_congr b, smooth_congr c,
    smooth_congr d, smooth_polar, smooth_disk]
  have mat := smooth_glue (x := x) (m i) u v
  exact ⟨fun ⟨h₂,hr,h₁⟩ => ⟨(mat.mp ⟨h₁,h₂⟩).1,hr,(mat.mp ⟨h₁,h₂⟩).2⟩,
    fun ⟨hu,hr,hv⟩ => ⟨(mat.mpr ⟨hu,hv⟩).2,hr,(mat.mpr ⟨hu,hv⟩).1⟩⟩

variable (m : Port → MatrixData)

theorem smooth_transition (e e' : OpenPartialHomeomorph (Space m) Model₃)
    (he : e ∈ (manifoldCharts m).atlas) (he' : e' ∈ (manifoldCharts m).atlas)
    (hx : x ∈ (e.symm.trans e').source) :
    ContDiffAt ℝ ∞ (e.symm.trans e') x := by
  have hc := (e.symm.trans e').continuousAt hx
  have h : ∀ᶠ p in 𝓝 x, p ∈ e.target ∧ e' (e.symm p) ∈ e'.target ∧
      e.symm p = e'.symm (e' (e.symm p)) := by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hx] with p hp
    exact ⟨hp.1,e'.map_source hp.2,(e'.left_inv hp.2).symm⟩
  rcases he with ⟨s,rfl⟩ | hs <;> rcases he' with ⟨t,rfl⟩ | ht
  · apply smooth_same hc
    exact h.mono fun p hp => central_same m s t p _ hp.1 hp.2.1 hp.2.2
  · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp ht
    apply (smooth_mixed m i continuousAt_id hc _).mp contDiffAt_id
    exact h.mono fun p hp => mixed_of_overlap m i s t p _ hp.1 hp.2.1 hp.2.2
  · obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hs
    apply (smooth_mixed m i hc continuousAt_id _).mpr contDiffAt_id
    exact h.mono fun p hp => mixed_of_overlap m i t s _ p hp.2.1 hp.1 hp.2.2.symm
  · obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hs
    obtain ⟨j,t,rfl⟩ := mem_iUnion.mp ht
    apply smooth_same hc
    exact h.mono fun p hp => tube_same m i j s t p _ hp.1 hp.2.1 hp.2.2

/-- Smooth three-dimensional manifold structure for arbitrary unimodular
attaching data, not just the three matrices in the prime family. -/
theorem smoothManifold :
    letI := manifoldCharts m
    IsManifold 𝓘(ℝ, Model₃) ∞ (Space m) := by
  let _ := manifoldCharts m
  apply isManifold_of_contDiffOn
  intro e e' he he' p hp
  exact (smooth_transition m e e' he he' hp.1).contDiffWithinAt

end S4Undecidability.FilledSpace

end
