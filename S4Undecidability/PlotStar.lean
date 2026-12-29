module

public import S4Undecidability.PlotCharts
public import S4Undecidability.DependentStar

/-!
# Smooth gluing for a dependent star

A plot on the glued space is smooth when it locally lifts to a smooth
plot on the center or an arm. The mixed-transition criterion ensures
that the choice of lift does not affect smoothness.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothAtlas

open Topology Set Filter
open scoped Manifold ContDiff Topology

def Regular {X : Type} [TopologicalSpace X] (P : (E → X) → E → Prop) : Prop :=
  (∀ {g h : E → X} {x : E}, g =ᶠ[𝓝 x] h → P g x → P h x) ∧
  (∀ y : X, ∃ p : Param P, y ∈ range p.f)

variable {I A : Type} {B : I → Type} {Z : Type}
  [TopologicalSpace A] [∀ i, TopologicalSpace (B i)] [TopologicalSpace Z]
  (D : DependentStar.Data I A B Z) (P : (E → A) → E → Prop)
  (Q : ∀ i, (E → B i) → E → Prop)

def glued (g : E → D.Space) (x : E) : Prop :=
  (∃ u, ContinuousAt u x ∧ P u x ∧ D.mid ∘ u =ᶠ[𝓝 x] g) ∨
    ∃ i v, ContinuousAt v x ∧ Q i v x ∧ D.side i ∘ v =ᶠ[𝓝 x] g

variable (hp : Regular P) (hq : ∀ i, Regular (Q i))
  (mixed : ∀ (i : I) (u : E → A) (v : E → B i) (x : E), ContinuousAt u x →
    ContinuousAt v x → (D.mid ∘ u) =ᶠ[𝓝 x] (D.side i ∘ v) → (P u x ↔ Q i v x))

include hp mixed in
theorem glued_mid {u : E → A} {x : E} (hu : ContinuousAt u x) :
    glued D P Q (D.mid ∘ u) x ↔ P u x := by
  refine ⟨?_, fun h => .inl ⟨u,hu,h,.rfl⟩⟩
  rintro (⟨v,_,h,e⟩ | ⟨i,v,hv,h,e⟩)
  · exact hp.1 (e.mono fun _ h => D.mid_inj h) h
  · exact (mixed i u v x hu hv e.symm).mpr h

include hq mixed in
theorem glued_side (i : I) {v : E → B i} {x : E} (hv : ContinuousAt v x) :
    glued D P Q (D.side i ∘ v) x ↔ Q i v x := by
  refine ⟨?_, fun h => .inr ⟨i,v,hv,h,.rfl⟩⟩
  rintro (⟨u,hu,h,e⟩ | ⟨j,u,_,h,e⟩)
  · exact (mixed i u v x hu hv e).mp h
  · have eq : j = i := (D.sides e.eq_of_nhds).1
    subst j
    exact (hq i).1 (e.mono fun _ h => (D.side_open i).injective h) h

include hp hq mixed

theorem regular_glued : Regular (glued D P Q) := by
  constructor
  · intro g h x e
    rintro (⟨u,c,p,hg⟩ | ⟨i,v,c,p,hg⟩)
    · exact .inl ⟨u,c,p,hg.trans e⟩
    · exact .inr ⟨i,v,c,p,hg.trans e⟩
  · rintro (a | ⟨i,b,hb⟩)
    · obtain ⟨p,y,rfl⟩ := hp.2 a
      refine ⟨⟨D.mid ∘ p.f,D.mid_open.comp p.embedding,?_⟩,y,rfl⟩
      intro u x hu
      exact (p.smooth u x hu).trans (glued_mid D P Q hp mixed
        (p.embedding.continuous.continuousAt.comp hu)).symm
    · obtain ⟨p,y,rfl⟩ := (hq i).2 b
      refine ⟨⟨D.side i ∘ p.f,(D.side_open i).comp p.embedding,?_⟩,y,?_⟩
      · intro u x hu
        exact (p.smooth u x hu).trans (glued_side D P Q hq mixed i
          (p.embedding.continuous.continuousAt.comp hu)).symm
      · change D.side i (p.f y) = _
        rw [DependentStar.Data.side, dite_eq_right hb]

theorem star : ∃ _c : ChartedSpace E D.Space, IsManifold 𝓘(ℝ,E) ∞ D.Space :=
  manifold _ (regular_glued D P Q hp hq mixed).1 (regular_glued D P Q hp hq mixed).2

end S4Undecidability.SmoothAtlas

end
