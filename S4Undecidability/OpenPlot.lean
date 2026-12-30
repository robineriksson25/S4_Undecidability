module

public import S4Undecidability.PlotStar
public import S4Undecidability.SmallCharts

/-!
# Smooth gluing for surgery on a family of identical tube models

Test a plot against every lift to the center or to a tube. The resulting
test reduces to the original smoothness condition on each piece.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothAtlas

open Topology Set Filter
open scoped Manifold ContDiff Topology

theorem regular_open {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {U : Set X} (ho : IsOpen U) : Regular (onOpen U) :=
  ⟨fun e h => h.congr_of_eventuallyEq (e.symm.mono fun _ h => congrArg Subtype.val h),
    cover_open ho⟩

variable {I A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
  (D : OpenStar.Data I A B Z) (P : (E → A) → E → Prop) (Q : (E → B) → E → Prop)
  (hp : Regular P) (hq : Regular Q)
  (mixed : ∀ (i : I) (u : E → A) (v : E → B) (x : E), ContinuousAt u x →
    ContinuousAt v x → (D.mid ∘ u) =ᶠ[𝓝 x] (D.side i ∘ v) → (P u x ↔ Q v x))

include hp hq mixed in
theorem openStar : ∃ _c : ChartedSpace E D.Space, IsManifold 𝓘(ℝ,E) ∞ D.Space := by
  let R (g : E → D.Space) (x : E) :=
    (∀ u, ContinuousAt u x → D.mid ∘ u =ᶠ[𝓝 x] g → P u x) ∧
    (∀ i v, ContinuousAt v x → D.side i ∘ v =ᶠ[𝓝 x] g → Q v x)
  apply manifold R
  · intro g h x e r
    exact ⟨fun u hu eq => r.1 u hu (eq.trans e.symm),
      fun i v hv eq => r.2 i v hv (eq.trans e.symm)⟩
  · rintro (a | ⟨i,b,hb⟩)
    · obtain ⟨p,y,rfl⟩ := hp.2 a
      refine ⟨⟨D.mid ∘ p.f,D.mid_open.comp p.embedding,?_⟩,y,rfl⟩
      intro u x hu
      have c := p.embedding.continuous.continuousAt.comp hu
      refine (p.smooth u x hu).trans ⟨fun h => ⟨?_,?_⟩,fun h => h.1 _ c .rfl⟩
      · exact fun _ _ e => hp.1 (e.symm.mono fun _ he => D.mid_inj he) h
      · exact fun j v hv e => (mixed j _ v x c hv e.symm).mp h
    · obtain ⟨p,y,rfl⟩ := hq.2 b
      refine ⟨⟨D.side i ∘ p.f,(D.side_open i).comp p.embedding,?_⟩,y,?_⟩
      · intro u x hu
        have c := p.embedding.continuous.continuousAt.comp hu
        refine (p.smooth u x hu).trans ⟨fun h => ⟨?_,?_⟩,fun h => h.2 i _ c .rfl⟩
        · exact fun v hv e => (mixed i v _ x hv c e).mpr h
        · exact fun _ _ _ e => hq.1 (e.symm.mono fun _ he => (D.sides he).2) h
      · change D.side i (p.f y) = _
        rw [OpenStar.Data.side, dite_eq_right hb]

end S4Undecidability.SmoothAtlas

end
