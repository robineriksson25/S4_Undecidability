module

public import S4Undecidability.ManifoldFilling

/-! # Actual transition equations on the open sets of the filling atlas -/

@[expose] public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Pants Attaching Peripheral Plane Topology Set TopologicalSpace EndChart Oriented

variable (m : Port → MatrixData)

theorem time_symm (t : T) (x : ℝ) : (timeCharts.chartAt t).symm x = (x : T) := by
  let h : Function.Surjective ((↑) : ℝ → T) := QuotientAddGroup.mk_surjective
  let a := h.hasRightInverse.choose t
  exact congrFun ((AddCircle.isLocalHomeomorph_coe (1 : ℝ)).localInverseAt_symm a) x

theorem central_rep (t : T) (x : Model₃) (hx : x ∈ (centralChart m t).target) :
    ∃ a : Base, (data m).mid a = (centralChart m t).symm x ∧
      a.1.val = x.2 ∧ a.2 = (x.1 : T) := by
  refine ⟨(planeCoordinates.symm x.2,(timeCharts.chartAt t).symm x.1),rfl,?_,time_symm t x.1⟩
  exact planeCoordinates.right_inv hx.2

theorem tube_rep (i : Port) (t : T) (x : Model₃) (hx : x ∈ (tubeChart m i t).target) :
    ∃ b : Interior, (data m).side i b = (tubeChart m i t).symm x ∧
      diskCoordinates b.2 = x.2 ∧ b.1 = (x.1 : T) := by
  refine ⟨((timeCharts.chartAt t).symm x.1,diskCoordinates.symm x.2),rfl,?_,time_symm t x.1⟩
  exact diskCoordinates.right_inv hx.2

/-- Coordinates agree up to the integral period of one angular variable. -/
def Same (x y : Model₃) := (x.1 : T) = (y.1 : T) ∧ x.2 = y.2

theorem central_same (s t : T) (x y : Model₃)
    (hx : x ∈ (centralChart m s).target) (hy : y ∈ (centralChart m t).target)
    (h : (centralChart m s).symm x = (centralChart m t).symm y) : Same x y := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := central_rep m s x hx
  obtain ⟨b,hb,hb₁,hb₂⟩ := central_rep m t y hy
  have := (data m).mid_inj (ha.trans (h.trans hb.symm))
  subst b
  exact ⟨ha₂.symm.trans hb₂,ha₁.symm.trans hb₁⟩

theorem tube_same (i j : Port) (s t : T) (x y : Model₃)
    (hx : x ∈ (tubeChart m i s).target) (hy : y ∈ (tubeChart m j t).target)
    (h : (tubeChart m i s).symm x = (tubeChart m j t).symm y) : Same x y := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := tube_rep m i s x hx
  obtain ⟨b,hb,hb₁,hb₂⟩ := tube_rep m j t y hy
  have := ((data m).sides (ha.trans (h.trans hb.symm))).2
  subst b
  exact ⟨ha₂.symm.trans hb₂,ha₁.symm.trans hb₁⟩

def Mixed (i : Port) (x y : Model₃) : Prop :=
  ∃ z : Overlap, (x.1 : T) = ((data m).left i z).2 ∧
    x.2 = ((data m).left i z).1.val ∧ (y.1 : T) = z.1 ∧
    y.2 = diskCoordinates ((data m).right z).2

theorem mixed_of_overlap (i : Port) (s t : T) (x y : Model₃)
    (hx : x ∈ (centralChart m s).target) (hy : y ∈ (tubeChart m i t).target)
    (h : (centralChart m s).symm x = (tubeChart m i t).symm y) : Mixed m i x y := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := central_rep m s x hx
  obtain ⟨b,hb,hb₁,hb₂⟩ := tube_rep m i t y hy
  obtain ⟨z,rfl,rfl⟩ := ((data m).crosses i a b).mp (ha.trans (h.trans hb.symm))
  exact ⟨z,ha₂.symm,ha₁.symm,hb₂.symm,hb₁.symm⟩

end S4Undecidability.FilledSpace

end
