module

public import S4Undecidability.SmoothReplacement

/-!
# From a locally framed embedded axis to a product tube

A map defined near the zero section may intersect itself away from the
axis. Compactness gives a single smaller neighborhood of injectivity.
Scaling in the transverse coordinates fits the full model into it.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Collar Framed Set Topology
open scoped Manifold ContDiff Topology

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]

/-- A local product along the circle. Different sheets may overlap.
We only require chart properties on an open neighborhood of the axis. -/
def TubeGerm (c : C(Solid.T,Y)) : Prop :=
  ∃ (f : Old → Y) (U : Set Old), IsOpen U ∧
    range Tubes.axis ⊆ U ∧ (∀ t, f (Tubes.axis t) = c t) ∧ IsLocalHomeomorphOn f U ∧
    ∀ (u : E → Old) (x : E), u x ∈ U → ContinuousAt u x →
      (oldPlot u x ↔ plot (f ∘ u) x)

def LocalFrame (c : C(Solid.T,Y)) : Prop := Function.Injective c ∧ TubeGerm c

private theorem restrictFrame (f : Old → Y) (U : Set Old) (ho : IsOpen U)
    (hu : range Tubes.axis ⊆ U) (loc : IsLocalHomeomorphOn f U)
    (compat : ∀ (u : E → Old) (x : E), u x ∈ U → ContinuousAt u x →
      (oldPlot u x ↔ plot (f ∘ u) x)) :
    ∃ g : Old → Old, IsOpenEmbedding g ∧ range g ⊆ U ∧
      (∀ t, g (Tubes.axis t) = Tubes.axis t) ∧ IsLocalHomeomorph (f ∘ g) ∧ Compatible (f ∘ g) := by
  let scaled (g : Old → Old) := ∃ (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1),
    g = Prod.map (id : Solid.T → Solid.T) (shrink r hr hr')
  obtain ⟨g,hg,sub,⟨r,hr,hr',hg'⟩,fix⟩ := shrink_with (id : Old → Old)
    (Homeomorph.refl Old).isOpenEmbedding U ho scaled
    (fun r hr hr' => ⟨r,hr,hr',rfl⟩)
    (fun t => hu (mem_range_self t))
  have mem (x) := sub (mem_range_self x)
  have localMap : IsLocalHomeomorph (f ∘ g) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (loc.comp hg.isLocalHomeomorph.isLocalHomeomorphOn (fun x _ => mem x))
  refine ⟨g,hg,sub,fix,localMap,?_⟩
  · intro u x hx
    refine Iff.trans ?_ (compat (g ∘ u) x (mem (u x)) (hg.continuous.continuousAt.comp hx))
    rw [hg']
    exact shrink_plot r hr hr' u x

theorem TubeGerm.extend {c : C(Solid.T,Y)} (h : TubeGerm c) :
    ∃ f : Old → Y, IsLocalHomeomorph f ∧ Compatible f ∧ ∀ t, f (Tubes.axis t) = c t := by
  obtain ⟨f,U,ho,hu,eq,loc,compat⟩ := h
  obtain ⟨g,_,_,fix,hl,hc⟩ := restrictFrame f U ho hu loc compat
  exact ⟨_,hl,hc,fun t => (congrArg f (fix t)).trans (eq t)⟩

theorem LocalFrame.toFrame [T2Space Y] {c : C(Solid.T,Y)} (h : LocalFrame c) :
    HasSmoothFrame c := by
  obtain ⟨inj,f,U,ho,hu,eq,loc,compat⟩ := h
  have axis : InjOn f (range Tubes.axis) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    rw [eq,eq] at e
    exact congrArg Tubes.axis (inj e)
  obtain ⟨V,hv,hsub,hinj⟩ := axis.exists_isOpen_superset
    (isCompact_range (show Continuous Tubes.axis by unfold Tubes.axis; fun_prop))
    (fun _ hx => loc.continuousAt (hu hx)) (by
      intro x hx
      obtain ⟨e,he,hf⟩ := loc x (hu hx)
      exact ⟨e.source,e.open_source.mem_nhds he,hf.symm ▸ e.injOn⟩)
  obtain ⟨g,hg,sub,fix,localMap,hc⟩ := restrictFrame f (U ∩ V) (ho.inter hv)
    (subset_inter hu hsub) (fun x hx => loc x hx.1) (fun u x hx => compat u x hx.1)
  have mem (x) := (sub (mem_range_self x)).2
  have inj' : Function.Injective (f ∘ g) := fun x y he =>
    hg.injective (hinj (mem x) (mem y) he)
  exact ⟨_, localMap.isOpenEmbedding_of_injective inj',hc,
    fun t => (congrArg f (fix t)).trans (eq t)⟩

end S4Undecidability.SmoothSurgery

end
