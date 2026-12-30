module

public import S4Undecidability.SmoothReplacement
public import S4Undecidability.ShiftFrame
public import S4Undecidability.ThinCurve

/-!
# Avoiding all previously framed circles

In a product tube, the other circles project to smooth curves in the
transverse three-ball on the open sets where they meet the tube. Pick a
single displacement outside all these images. This step requires neither
transversality nor any condition on self-intersections of the projections.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Collar Framed Set Topology Filter
open scoped Manifold ContDiff Topology

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]

private def coord : E →L[ℝ] ℝ := EuclideanSpace.proj 0

private def line (t : ℝ) : E := t • EuclideanSpace.single 0 (1 : ℝ)

private theorem coord_line (t : ℝ) : coord (line t) = t := by
  simp [coord,line]

/-- Test the core as a four-variable plot depending on a single coordinate. -/
private theorem core_plot {c : C(Solid.T,Y)} (hc : HasSmoothFrame c) (x : E) :
    plot (fun p => c (coord p : Solid.T)) x := by
  obtain ⟨g,_,hg,he⟩ := hc
  let a := fun p => Tubes.axis (coord p : Solid.T)
  have ha : Continuous a := by unfold a Tubes.axis; fun_prop
  have eq : (fun p => c (coord p : Solid.T)) = g ∘ a := funext fun _ => (he _).symm
  rw [eq, ← hg a x ha.continuousAt]
  refine ⟨?_,contDiffAt_const⟩
  change ContDiffAt ℝ ∞ (fun p => FilledSpace.phase (coord p : Solid.T)) x
  simp only [FilledSpace.phase_real]
  have h : ContDiffAt ℝ ∞ (fun p => (↑(2 * Real.pi * coord p) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul coord.contDiff.contDiffAt)
  exact (h.mul contDiffAt_const).cexp

variable (f : Old → Y) (hf : IsOpenEmbedding f)

def chart : OpenPartialHomeomorph Old Y := by
  let := ball_contractible 3
  exact hf.toOpenPartialHomeomorph f

def transverse (c : C(Solid.T,Y)) (t : ℝ) : Spheres.E 3 :=
  ((chart f hf).symm (c (t : Solid.T))).2.val

def times (c : C(Solid.T,Y)) : Set ℝ :=
  (fun t : ℝ => c (t : Solid.T)) ⁻¹' (chart f hf).target

omit [ChartedSpace E Y] in
theorem times_open (c : C(Solid.T,Y)) : IsOpen (times f hf c) :=
  (chart f hf).open_target.preimage (by fun_prop)

theorem smooth_transverse (h : Compatible f) {c : C(Solid.T,Y)} (hc : HasSmoothFrame c)
    (t : ℝ) (ht : t ∈ times f hf c) : ContDiffAt ℝ ∞ (transverse f hf c) t := by
  let p := chart f hf
  let w := fun x => c (coord x : Solid.T)
  have hw : Continuous w := by unfold w; fun_prop
  have hm : w (line t) ∈ p.target := by unfold w; rw [coord_line]; exact ht
  have hu : ContinuousAt (p.symm ∘ w) (line t) :=
    (p.symm.continuousAt hm).comp hw.continuousAt
  have eq : f ∘ p.symm ∘ w =ᶠ[𝓝 (line t)] w :=
    by
      filter_upwards [hw.continuousAt (p.open_target.mem_nhds hm)] with _ hz
      exact p.right_inv hz
  have hp : plot (f ∘ p.symm ∘ w) (line t) :=
    (core_plot hc _).congr_of_eventuallyEq eq
  have hd := ((h _ _ hu).mpr hp).2
  have hl : ContDiffAt ℝ ∞ line t := contDiffAt_id.smul contDiffAt_const
  have hr := hd.comp t hl
  simp only [Function.comp_def, w, coord_line] at hr
  exact hr

/-- A single framed representative, without any avoidance requirement. -/
def Individual (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y] : Prop :=
  ∀ c : C(Solid.T,Y), ∃ g, HasSmoothFrame g ∧ c.Homotopic g

theorem avoidance (one : Individual Y) : Avoidance (HasSmoothFrame (Y := Y)) := by
  intro c s hs
  obtain ⟨g,⟨f,hf,h,he⟩,hg⟩ := one c
  obtain ⟨v,hv,avoid⟩ := escape (fun i : s => times f hf i.val)
    (fun i => transverse f hf i.val) (fun i => times_open f hf _)
    (fun i => smooth_transverse f hf h (hs _ i.property))
  refine ⟨_,parallel_frame f hf h v hv,hg.trans (parallel_homotopic f hf v hv g he),?_⟩
  intro k hk
  apply disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective b
  let z : Old := (a,⟨v,mem_ball_zero_iff.mpr (hv.trans (by norm_num))⟩)
  let p := chart f hf
  have hz : z ∈ p.source := mem_univ _
  have eq : k (t : Solid.T) = p z := hb
  have ht : t ∈ times f hf k := by
    change k (t : Solid.T) ∈ p.target
    rw [eq]; exact p.map_source hz
  apply avoid ⟨k,hk⟩ t ht
  change (p.symm (k (t : Solid.T))).2.val = v
  rw [eq,p.left_inv hz]

theorem framed_family [T2Space Y] (one : Individual Y) (f : Six.Idx → C(Solid.T,Y)) :
    ∃ d : Tubes Y, (∀ i, Compatible (d.tube i)) ∧ ∀ i, (f i).Homotopic (d.circle i) := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  obtain ⟨c,hc,hd⟩ := disjoint_family (avoidance one) f
  obtain ⟨d,h,e⟩ := simultaneous c (fun i => (hc i).1) hd
  exact ⟨d,h,fun i => by rw [e]; exact (hc i).2⟩

end S4Undecidability.SmoothSurgery

end
