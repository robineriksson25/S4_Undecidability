module

public import S4Undecidability.SmoothFrame
public import S4Undecidability.OpenPlot
public import S4Undecidability.NewPlot

/-!
# Smooth surgery from separate frames

Shrink each disk coordinate by a positive constant. The smooth structures
on the exterior and on the inserted pieces then agree on their overlaps.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Collar Framed Set Topology Filter
open scoped Manifold ContDiff Topology

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]

theorem shrink_plot (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (u : E → Old) (x : E) :
    oldPlot u x ↔ oldPlot (Prod.map (id : Solid.T → Solid.T) (shrink r hr hr') ∘ u) x := by
  apply and_congr_right
  intro _
  change ContDiffAt ℝ ∞ (fun t => (u t).2.val) x ↔
    ContDiffAt ℝ ∞ (fun t => r • (u t).2.val) x
  exact ⟨fun h => h.const_smul r, fun h => by
    simpa only [inv_smul_smul₀ hr.ne'] using h.const_smul r⁻¹⟩

theorem Compatible.shrink_frame {f : Old → Y} (h : Compatible f)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    Compatible (f ∘ Prod.map (id : Solid.T → Solid.T) (shrink r hr hr')) := by
  intro u x hu
  let g := Prod.map (id : Solid.T → Solid.T) (shrink r hr hr')
  have hg : Continuous g := continuous_id.prodMap (shrink_open r hr hr').continuous
  refine Iff.trans ?_ (h (g ∘ u) x (hg.continuousAt.comp hu))
  exact shrink_plot r hr hr' u x

variable [T2Space Y]

theorem simultaneous (c : Six.Idx → C(Solid.T,Y)) (fr : ∀ i, HasSmoothFrame (c i))
    (apart : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ d : Tubes Y, (∀ i, Compatible (d.tube i)) ∧ ∀ i, d.circle i = c i := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  obtain ⟨U,ho,hu,hd⟩ := neighborhoods (fun i => range (c i))
    (fun i => isCompact_range (c i).continuous) apart
  choose f hf hc he using fr
  choose g hg sub chart eq using fun i => shrink_with (f i) (hf i) (U i) (ho i)
    Compatible (hc i).shrink_frame (fun x => hu i ⟨x,(he i x).symm⟩)
  exact ⟨⟨g,hg,fun i j h => (hd h).mono (sub i) (sub j)⟩,chart,
    fun i => ContinuousMap.ext fun x => (eq i x).trans (he i x)⟩

variable (d : Tubes Y)

theorem mixed (i : Six.Idx) (hc : Compatible (d.tube i))
    (u : E → d.outside) (v : E → New) (x : E) (hu : ContinuousAt u x)
    (h : d.data.mid ∘ u =ᶠ[𝓝 x] d.data.side i ∘ v) :
    onOpen d.outside u x ↔ newPlot v x := by
  let := overlap_connected
  let c := (d.data.open_left i).toOpenPartialHomeomorph (d.data.left i)
  have he : ∀ᶠ t in 𝓝 x, ∃ z, d.data.left i z = u t ∧ fresh z = v t :=
    h.mono fun t ht => (d.data.crosses i (u t) (v t)).mp ht
  have hx : u x ∈ c.target := by
    obtain ⟨w,hw,_⟩ := he.self_of_nhds
    exact ⟨w,mem_univ _,hw⟩
  let z := c.symm ∘ u
  have hz : ContinuousAt z x := (c.symm.continuousAt hx).comp hu
  have eq : ∀ᶠ t in 𝓝 x, d.data.left i (z t) = u t ∧ fresh (z t) = v t := by
    filter_upwards [he] with t ht
    obtain ⟨w,hw,hv⟩ := ht
    have e : z t = w := by
      change c.symm (u t) = w
      rw [← hw]
      exact c.left_inv (show w ∈ (Set.univ : Set Overlap) from mem_univ _)
    rw [e]
    exact ⟨hw,hv⟩
  have el : d.tube i ∘ old ∘ z =ᶠ[𝓝 x] Subtype.val ∘ u :=
    eq.mono fun _ ht => congrArg Subtype.val ht.1
  have er : fresh ∘ z =ᶠ[𝓝 x] v := eq.mono fun _ ht => ht.2
  have hl : onOpen d.outside u x ↔ plot (d.tube i ∘ old ∘ z) x :=
    ⟨fun H => H.congr_of_eventuallyEq el, fun H => H.congr_of_eventuallyEq el.symm⟩
  exact hl.trans ((hc _ x (open_old.continuous.continuousAt.comp hz)).symm.trans
    ((show oldPlot (old ∘ z) x ↔ newPlot (fresh ∘ z) x from transition z x).trans
      ⟨regular_new.1 er, regular_new.1 er.symm⟩))

theorem smooth [IsManifold 𝓘(ℝ,E) ∞ Y] (hc : ∀ i, Compatible (d.tube i)) :
    ∃ _ : ChartedSpace E d.Space, IsManifold 𝓘(ℝ,E) ∞ d.Space :=
  openStar d.data (onOpen d.outside) newPlot (regular_open d.open_outside) regular_new
    (fun i u v x hu _ => mixed d i (hc i) u v x hu)

end S4Undecidability.SmoothSurgery

end
