module

public import S4Undecidability.FramedCovers

/-! # The new overlap kills exactly the old core circle

Transport along the unchanged exterior in the forward direction. The
synchronized access paths make the square commute on the nose. Pull the
generator of the old core back along the old boundary isomorphism, so
there is no choice of sign hidden in the new polar coordinates.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed.Tubes

open Collar Set Topology OAI.AlgebraicTopology.VanKampen Subgroup

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [PathConnectedSpace Y] (d : Tubes Y)

def forward : d.before.CenterGroup ≃* d.after.CenterGroup :=
  (MulEquiv.ofBijective (FundamentalGroup.map d.inside d.before.center)
    (chart_bijective d.data.centerChart.symm _)).op

theorem onBand_mem (i : Six.Idx) (x : d.before.E i ()) :
    d.data.mid (d.before.leftInclusion i () x) ∈ d.after.E i () := by
  obtain ⟨y,hy⟩ := x
  obtain ⟨z,rfl⟩ := hy
  exact ⟨z,rfl⟩

def onBand (i : Six.Idx) : C(d.before.E i (),d.after.E i ()) :=
  ⟨fun x => ⟨_,d.onBand_mem i x⟩, (d.data.mid_open.continuous.comp
    (d.before.leftInclusion i ()).continuous).subtype_mk _⟩

theorem onBand_eq (i : Six.Idx) :
    d.onBand i = ((d.bandChart i).trans (d.data.edgeChart i).symm).toContinuousMap := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (d.bandChart i).symm.surjective x
  change _ = (d.data.edgeChart i).symm (d.bandChart i ((d.bandChart i).symm z))
  rw [Homeomorph.apply_symm_apply]
  rfl

def across (i : Six.Idx) : d.before.OverlapGroup i () ≃* d.after.OverlapGroup i () :=
  (MulEquiv.ofBijective (FundamentalGroup.map (d.onBand i) (d.before.overlapBasepoint i ()))
    (by rw [onBand_eq]; exact chart_bijective _ _)).op

theorem square (i : Six.Idx) (x : d.before.OverlapGroup i ()) :
    d.forward (d.before.left i () x) = d.after.left i () (d.across i x) := by
  apply toPathClass_injective
  change (toPathClass (mapBasedLoops (d.before.leftInclusion i ()) (d.before.leftPath i ()) x)).map
      d.inside = toPathClass (mapBasedLoops (d.after.leftInclusion i ()) _ (d.across i x))
  erw [toPathClass_mapBasedLoops, map_trans, map_trans, map_rev, toPathClass_mapBasedLoops]
  change _ = (d.before.leftPath i ()).map d.inside ▷
    ((toPathClass x).map (d.onBand i)).map (d.after.leftInclusion i ()) ▷
    ((d.before.leftPath i ()).map d.inside).symm
  erw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

def coreLoop (i : Six.Idx) : d.before.SideGroup i :=
  toLoop (Path.Homotopic.Quotient.mk ((Attaching.loop 1).map (d.sectionMap i).continuous))

omit [T2Space Y] [PathConnectedSpace Y] in
private theorem section_surjective (i : Six.Idx) :
    Function.Surjective (FundamentalGroup.map (d.sectionMap i) 0) := by
  let := ball_contractible 3
  let p := angular (d.oldChart i)
  have he : p.comp (d.sectionMap i) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    change (d.oldChart i ((d.oldChart i).symm (axis x))).1 = x
    rw [Homeomorph.apply_symm_apply]
    rfl
  have bij : Function.Bijective (FundamentalGroup.map (p.comp (d.sectionMap i)) 0) := by
    rw [he]
    exact chart_bijective (Homeomorph.refl _) _
  intro y
  obtain ⟨x,hx⟩ := bij.surjective (FundamentalGroup.map p _ y)
  refine ⟨x,(angular_bijective (d.oldChart i) _).injective ?_⟩
  refine Eq.trans ?_ hx
  apply CategoryTheory.End.ext
  exact (Path.Homotopic.Quotient.map_comp (p := x.toPath) (f := d.sectionMap i) (g := p)).symm

theorem core_generates (i : Six.Idx) : zpowers (d.coreLoop i) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,hx⟩ := d.section_surjective i (MulOpposite.unop y)
  let φ := (FundamentalGroup.map (d.sectionMap i) 0).op
  let z := MulOpposite.op x
  have hz : φ z = y := congrArg MulOpposite.op hx
  have h : z = Oriented.once ^ (Oriented.degree z).toAdd := by
    apply Oriented.degree.injective
    rw [map_zpow, Oriented.degree_once, ← ofAdd_zsmul]
    simp
  apply mem_zpowers_iff.mpr
  refine ⟨(Oriented.degree z).toAdd, ?_⟩
  change (φ Oriented.once) ^ _ = _
  exact (map_zpow φ Oriented.once _).symm.trans ((congrArg φ h.symm).trans hz)

/-- The core with its given angular parametrization. -/
def circle (i : Six.Idx) : C(Solid.T,Y) :=
  (into (range (d.tube i))).comp (d.sectionMap i)

omit [T2Space Y] [PathConnectedSpace Y] in
private theorem move {a b : Y} (v w : Arrow a b) (p : Arrow b b) :
    IsConj (toLoop (w ▷ p ▷ w.symm)) (toLoop (v ▷ p ▷ v.symm)) := by
  refine isConj_iff.mpr ⟨toLoop (v ▷ w.symm),?_⟩
  apply toPathClass_injective
  simp [Path.Homotopic.Quotient.trans_assoc]

theorem core_compare (i : Six.Idx) (w : Arrow d.before.basepoint (d.core i 0)) :
    IsConj (mapBasedLoops (d.circle i) w Oriented.once) (d.before.fromV i (d.coreLoop i)) :=
  move (d.before.connectingPath i ()) w ((toPathClass Oriented.once).map (d.circle i))

/-- Pull the core back to a generator of the common boundary. -/
theorem killed (i : Six.Idx) :
    ∃ z : d.after.OverlapGroup i (), zpowers z = ⊤ ∧
      d.before.fromU (d.forward.symm (d.after.left i () z)) =
        d.before.fromV i (d.coreLoop i) := by
  let e := MulEquiv.ofBijective _ (d.tubes.bijective i)
  let x := e.symm (d.coreLoop i)
  have hx : d.before.right i () x = d.coreLoop i := e.apply_symm_apply _
  refine ⟨d.across i x,?_,?_⟩
  · apply top_unique
    intro y _
    obtain ⟨a,rfl⟩ := (d.across i).surjective y
    have ha : e a ∈ zpowers (d.coreLoop i) := by rw [core_generates]; exact mem_top _
    obtain ⟨n,hn⟩ := mem_zpowers_iff.mp ha
    apply mem_zpowers_iff.mpr
    refine ⟨n,?_⟩
    rw [← map_zpow]
    apply congrArg (d.across i)
    apply e.injective
    rw [map_zpow, show e x = d.coreLoop i from hx, hn]
  · rw [← square, MulEquiv.symm_apply_apply]
    exact (Gluing.agree d.before i x).trans (congrArg (d.before.fromV i) hx)

end S4Undecidability.Framed.Tubes

end
