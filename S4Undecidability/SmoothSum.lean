module

public import S4Undecidability.ConnectedSum
public import S4Undecidability.SmoothNeck
public import S4Undecidability.PlotStar

@[expose] public section
noncomputable section

namespace S4Undecidability.SumGeometry

open Set Topology Filter SmoothAtlas Puncture
open scoped Manifold ContDiff Topology

theorem mixed {I A : Type} {B : I → Type} [TopologicalSpace A] [∀ i, TopologicalSpace (B i)]
    [Finite I] [T2Space A] [∀ i, T2Space (B i)]
    [ChartedSpace E A] [∀ i, ChartedSpace E (B i)]
    (a : Balls I A) (b : ∀ i, Balls Unit (B i)) (ha : Compatible a)
    (hb : ∀ i, Compatible (b i)) (i : I) (u : E → a.outside)
    (v : E → (b i).outside) (x : E) (hu : ContinuousAt u x) (_ : ContinuousAt v x)
    (h : (join a b).mid ∘ u =ᶠ[𝓝 x] (join a b).side i ∘ v) :
    onOpen a.outside u x ↔ onOpen (b i).outside v x := by
  let _ := neck_sc
  let c := (a.open_neck i).toOpenPartialHomeomorph (a.neck i)
  have he : ∀ᶠ t in 𝓝 x, ∃ z, a.neck i z = u t ∧ (b i).neck () (flip z) = v t :=
    h.mono fun t ht => ((join a b).crosses i (u t) (v t)).mp ht
  have hx : u x ∈ c.target := by
    obtain ⟨z,hz,_⟩ := he.self_of_nhds
    exact ⟨z,mem_univ _,hz⟩
  let z := c.symm ∘ u
  have hz : ContinuousAt z x := (c.symm.continuousAt hx).comp hu
  have eq : ∀ᶠ t in 𝓝 x, a.neck i (z t) = u t ∧ (b i).neck () (flip (z t)) = v t := by
    filter_upwards [he] with t ht
    obtain ⟨w,hw,hv⟩ := ht
    have e : z t = w := by
      change c.symm (u t) = w
      rw [← hw]
      exact c.left_inv (show w ∈ (Set.univ : Set Neck) from mem_univ _)
    rw [e]
    exact ⟨hw,hv⟩
  have el : a.ball i ∘ polar ∘ z =ᶠ[𝓝 x] Subtype.val ∘ u :=
    eq.mono fun _ ht => congrArg Subtype.val ht.1
  have er : (b i).ball () ∘ polar ∘ flip ∘ z =ᶠ[𝓝 x] Subtype.val ∘ v :=
    eq.mono fun _ ht => congrArg Subtype.val ht.2
  have move {X : Type} [TopologicalSpace X] [ChartedSpace E X]
      {f g : E → X} (e : f =ᶠ[𝓝 x] g) : plot f x ↔ plot g x :=
    ⟨fun h => h.congr_of_eventuallyEq e.symm, fun h => h.congr_of_eventuallyEq e⟩
  have hp := open_polar.continuous.continuousAt.comp hz
  have hq := open_polar.continuous.continuousAt.comp (flip.continuous.continuousAt.comp hz)
  have nth (w : Neck) : (polar w).val ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_polar w).trans_ne w.2.property.1.ne')
  change plot (Subtype.val ∘ u) x ↔ plot (Subtype.val ∘ v) x
  rw [← move el, ← move er, ← ha i (polar ∘ z) x hp,
    ← hb i () (polar ∘ flip ∘ z) x hq]
  constructor
  · intro h
    have h' := (smooth_turn (nth (z x))).comp x h
    simpa only [Function.comp_def, turn_polar] using h'
  · intro h
    have h' := (smooth_turn (nth (flip (z x)))).comp x h
    simpa only [Function.comp_def, turn_polar, flip_flip] using h'

end S4Undecidability.SumGeometry

namespace S4Undecidability.Initial

open SumGeometry Construction SmoothAtlas
open scoped Manifold ContDiff Topology

local instance armCharts (i : Six.Idx) : ChartedSpace E (Solid.T × Summand₃ i) :=
  productCharts i

local instance armHausdorff (i : Six.Idx) : T2Space (Summand₃ i) := FilledSpace.hausdorff _

theorem smooth : ∃ _ : ChartedSpace E Space, IsManifold 𝓘(ℝ,E) ∞ Space := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  let armSmooth (i : Six.Idx) := product_smooth i
  apply star data (onOpen central.outside) (fun i => onOpen (arms i).outside)
  · exact ⟨fun e h => h.congr_of_eventuallyEq (e.symm.mono fun _ h => congrArg Subtype.val h),
      cover_open central.open_outside⟩
  · intro i
    exact ⟨fun e h => h.congr_of_eventuallyEq (e.symm.mono fun _ h => congrArg Subtype.val h),
      cover_open (arms i).open_outside⟩
  · exact mixed central arms central_compatible arms_compatible

end S4Undecidability.Initial

end
