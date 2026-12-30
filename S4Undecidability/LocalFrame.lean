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

/-- Only the axis is required to be globally injective. Off the indicated
open neighborhood neither continuity nor smoothness is required. -/
def LocalFrame (c : C(Solid.T,Y)) : Prop :=
  Function.Injective c ∧ ∃ (f : Old → Y) (U : Set Old), IsOpen U ∧
    range Tubes.axis ⊆ U ∧ (∀ t, f (Tubes.axis t) = c t) ∧ IsLocalHomeomorphOn f U ∧
    ∀ (u : E → Old) (x : E), u x ∈ U → ContinuousAt u x →
      (oldPlot u x ↔ plot (f ∘ u) x)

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
  let scaled (g : Old → Old) := ∃ (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1),
    g = Prod.map (id : Solid.T → Solid.T) (shrink r hr hr')
  obtain ⟨g,hg,sub,⟨r,hr,hr',hg'⟩,fix⟩ := shrink_with (id : Old → Old)
    (Homeomorph.refl Old).isOpenEmbedding (U ∩ V) (ho.inter hv) scaled
    (fun r hr hr' => ⟨r,hr,hr',rfl⟩)
    (fun t => ⟨hu (mem_range_self t),hsub (mem_range_self t)⟩)
  have mem (x) := sub (mem_range_self x)
  have localMap : IsLocalHomeomorph (f ∘ g) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (loc.comp hg.isLocalHomeomorph.isLocalHomeomorphOn (fun x _ => (mem x).1))
  refine ⟨f ∘ g,localMap.isOpenEmbedding_of_injective ?_,?_,?_⟩
  · intro x y he
    exact hg.injective (hinj (mem x).2 (mem y).2 he)
  · intro u x hx
    refine Iff.trans ?_ (compat (g ∘ u) x (mem (u x)).1 (hg.continuous.continuousAt.comp hx))
    rw [hg']
    apply and_congr_right
    intro _
    change ContDiffAt ℝ ∞ (fun t => (u t).2.val) x ↔
      ContDiffAt ℝ ∞ (fun t => r • (u t).2.val) x
    exact ⟨fun h => h.const_smul r, fun h => by
      simpa only [inv_smul_smul₀ hr.ne'] using h.const_smul r⁻¹⟩
  · intro t
    exact (congrArg f (fix t)).trans (eq t)

end S4Undecidability.SmoothSurgery

end
