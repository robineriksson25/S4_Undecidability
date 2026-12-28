module

public import S4Undecidability.FramedSurgery

/-!
# From prescribed words to free homotopy classes of circles

The word data live in the initial space and do not depend on the tubes.
Any simultaneous framed approximation, up to ordinary unbased homotopy,
suffices for the topological surgery theorem.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed

open OAI.AlgebraicTopology VanKampen AugmentedSingular
open Solid

variable {Y : Type} [TopologicalSpace Y] {b : Y}

def closePath (p : Path b b) : C(T,Y) :=
  ⟨AddCircle.liftIco 1 0 p.extend,
    AddCircle.liftIco_zero_continuous (by rw [p.extend_zero, p.extend_one])
      p.extend.continuous.continuousOn⟩

theorem close_zero (p : Path b b) : closePath p 0 = b := by
  have h := AddCircle.liftIco_zero_coe_apply (f := p.extend)
    (show (0 : ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  simpa [closePath] using h

theorem close_loop (p : Path b b) :
    ((Attaching.loop 1).map (closePath p).continuous).cast
      (close_zero p).symm (close_zero p).symm = p := by
  apply Path.ext
  funext t
  change closePath p ((1 : ℤ) • ((t : ℝ) : T)) = p t
  rw [one_smul]
  rcases t.property.2.eq_or_lt with h | h
  · have ht : t = 1 := Subtype.ext h
    rw [ht, p.target]
    change closePath p ((1 : ℝ) : T) = _
    rw [AddCircle.coe_period, close_zero]
  · exact (AddCircle.liftIco_zero_coe_apply (f := p.extend) ⟨t.property.1,h⟩).trans
      (p.extend_extends' t)

private theorem constant_access {a : Y} (h : a = b) (p : Arrow a a) :
    let w := (Path.Homotopic.Quotient.refl b).cast rfl h
    w ▷ p ▷ w.symm = p.cast h.symm h.symm := by
  subst a; simp

theorem circle_of_loop (g : Loops Y b) :
    ∃ f : C(T,Y), ∃ w : Arrow b (f 0), mapBasedLoops f w Oriented.once = g := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPathClass g)
  refine ⟨closePath p,(Path.Homotopic.Quotient.refl b).cast rfl (close_zero p),?_⟩
  apply toPathClass_injective
  have h := congrArg Path.Homotopic.Quotient.mk (close_loop p)
  rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map] at h
  exact (constant_access (close_zero p) _).trans (h.trans hp)

theorem move_circle {f g : C(T,Y)} (H : f.Homotopy g) (w : Arrow b (f 0)) :
    mapBasedLoops g (w ▷ Path.Homotopic.Quotient.mk (H.evalAt 0)) Oriented.once =
      mapBasedLoops f w Oriented.once := by
  have sq := (Path.Homotopic.Quotient.eq.mpr
    (Path.Homotopic.map_trans_evalAt H (Attaching.loop 1)))
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map] at sq
  apply toPathClass_injective
  let a := Path.Homotopic.Quotient.mk (H.evalAt 0)
  let l := Path.Homotopic.Quotient.mk (Attaching.loop 1)
  change (w ▷ a) ▷ l.map g ▷ (w ▷ a).symm = w ▷ l.map f ▷ w.symm
  have e : l.map f ▷ a = a ▷ l.map g := sq
  rw [rev_trans, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc a, ← e, Path.Homotopic.Quotient.trans_assoc]
  simp

/-- Only this geometric approximation problem remains for the frames.
It does not mention group presentations or the post-surgery space. -/
def FramedApproximation (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ f : Six.Idx → C(T,Y), ∃ d : Tubes Y, ∀ i, (f i).Homotopic (d.circle i)

theorem realize_words (approx : FramedApproximation Y) (s : Loops Y b ≃* Eliminate.Start)
    (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex) :
    ∃ d : Tubes Y, Tubes.Represents s R V d.circle := by
  choose f w h using fun i => circle_of_loop (s.symm (Eliminate.surgeryWord R V i))
  obtain ⟨d,hd⟩ := approx f
  refine ⟨d,fun i => ?_⟩
  obtain ⟨H⟩ := hd i
  refine ⟨w i ▷ Path.Homotopic.Quotient.mk (H.evalAt 0), Or.inl ?_⟩
  rw [move_circle, h, s.apply_symm_apply]

/-- The same initial manifold and approximation theorem work for all
codes in the reduction. No computable choice of tubes is asserted. -/
theorem realize_codes [T2Space Y] [CompactSpace Y] {C : StarCover Six.Idx Unit Y}
    (sum : Construction.Sum C) (approx : FramedApproximation Y)
    {c : Family.Code} (hc : Certificate.SurgeryCode c) :
    ∃ d : Tubes Y, Certificate.ClosedFour d.Space ∧ PathConnectedSpace d.Space ∧
      FourManifold.IntegralHomologySphere d.Space ∧
      ∃ x : d.Space, Nonempty (FundamentalGroup d.Space x ≃* PresentedGroup (Presentation.decode c)) := by
  let := C.connected
  obtain ⟨R,V,he⟩ := hc
  obtain ⟨d,h⟩ := realize_words approx (sum.charts.start C.basepoint) R V
  obtain ⟨closed,connected,group,sphere⟩ := d.realization R V sum h
  rw [he]
  exact ⟨d,closed,connected,sphere,d.after.basepoint,group⟩

end S4Undecidability.Framed

end
