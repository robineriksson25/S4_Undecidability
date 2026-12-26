module

public import S4Undecidability.EndChart
public import S4Undecidability.Peripheral
public import S4Undecidability.Transport

/-!
# Recover the filling group from pointwise collar transitions

The hypotheses refer only to the charts and their pointwise transitions.
No assumption about induced maps, conjugacy or winding numbers is needed.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Filling

open Solid Pants Peripheral Attaching EndChart OAI.AlgebraicTopology.VanKampen

private theorem based_cast {D : Type} [TopologicalSpace D] {d a b : D}
    (w : Arrow d a) (h : a = b) (p : Path b b) :
    w ▷ Path.Homotopic.Quotient.mk (p.cast h h) ▷ w.symm =
      w.cast rfl h.symm ▷ Path.Homotopic.Quotient.mk p ▷ (w.cast rfl h.symm).symm := by
  subst b; simp

theorem direct (i : Port) (m : MatrixData) (v : C(Torus, Base))
    (hv : ∀ x, v x = torus i (glue m x)) (p : Path (0 : Torus) 0) :
    ∃ w : Arrow origin (v 0), toPathClass (boundaryLoop i (applyLoop m p)) =
      w ▷ Path.Homotopic.Quotient.mk (p.map v.continuous) ▷ w.symm := by
  have h : torus i 0 = v 0 := by rw [hv]; simp [glue]; rfl
  have eq : (applyLoop m p).map (torus i).continuous = (p.map v.continuous).cast h h := by
    apply Path.ext
    funext t
    exact (hv (p t)).symm
  refine ⟨(access i).cast rfl h.symm, ?_⟩
  erw [boundaryLoop, toPathClass_mapBasedLoops, toPathClass_toLoop,
    ← Path.Homotopic.Quotient.mk_map, eq, based_cast]

variable {Y : Type} [TopologicalSpace Y] (P : StarCover Port Unit Y)
  (d : Solid.Charts P) (chart : P.U ≃ₜ Base)

def slice (i : Port) : C(Torus, P.E i P.preferred) :=
  ⟨fun x => (d.collar i).symm (x.1,x.2,height i), by fun_prop⟩

theorem in_slice (i : Port) (h : P.overlapBasepoint i P.preferred = slice P d i 0)
    (p : Path (0 : Torus) 0) :
    inCollar P d i p = toLoop (Path.Homotopic.Quotient.mk
      ((p.map (slice P d i).continuous).cast h h)) := by
  apply (coordinates (d.collar i) _).injective
  rw [inCollar, MulEquiv.apply_symm_apply]
  generalize P.overlapBasepoint i P.preferred = a at h ⊢
  subst a
  exact (coordinates_slice (d.collar i) (slice P d i) (height i)
    (fun x => (d.collar i).apply_symm_apply _) p).symm

def basePath : Arrow origin (chart P.center) :=
  letI := Plane.cover.connected
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)

def toBase : P.CenterGroup ≃* Loops Base origin :=
  MulEquiv.ofBijective _ (Tube.based_bijective chart.toContinuousMap P.center origin
    (basePath P chart) (Collar.chart_bijective chart P.center))

variable {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q)

/-- The transition function of the open cover, in the actual collar coordinates. -/
def Transition (prime : q.Prime) (hq : 7 ≤ q) : Prop :=
  ∀ i x, chart (P.leftInclusion i P.preferred ((d.collar i).symm x)) =
    ((attach (filling prime hq i) i x).1.val, (attach (filling prime hq i) i x).2)

theorem matches_of_transition
    (base : ∀ i, P.overlapBasepoint i P.preferred = slice P d i 0)
    (transition : Transition P d chart prime hq) :
    Matches P d prime hq ((toBase P chart).trans marking).symm := by
  intro i p
  left
  let f := P.leftInclusion i P.preferred
  let v := chart.toContinuousMap.comp (f.comp (slice P d i))
  have hv (x : Torus) : v x = torus i (glue (filling prime hq i) x) :=
    (transition i (x.1,x.2,height i)).trans (attach_slice _ _ x)
  obtain ⟨w, hw⟩ := direct i _ v hv p
  have hc := Transport.compare (slice P d i) f chart.toContinuousMap (base i)
    (P.leftPath i P.preferred) (basePath P chart) p _ w hw
  change IsConj (boundaryLoop i _) (toBase P chart (P.left i P.preferred _)) at hc
  rw [← in_slice P d i (base i) p] at hc
  have hm := (toBase P chart).symm.toMonoidHom.map_isConj hc
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hm
  rw [← read_boundary, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]
  exact hm

/-- Rechoose only the overlap points and access paths. The central
basepoint, underlying open sets and all their inclusions stay unchanged. -/
def normalized : StarCover Port Unit Y :=
  { P with
    overlapBasepoint := fun i _ => slice P d i 0
    leftPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧
    rightPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧ }

/-- In particular, neither the access paths nor the overlap basepoints of
the given cover need to agree with the paths used in the computation. -/
theorem group_of_transition (transition : Transition P d chart prime hq) :
    Nonempty (FundamentalGroup Y P.basepoint ≃* Lift.FillingGroup q (Lift.slope q)) := by
  let Q := normalized P d
  let c : Solid.Charts Q := ⟨d.tube, d.collar, d.angle⟩
  exact group_of_gluing prime hq Q c _
    (matches_of_transition Q c chart prime hq (fun _ => rfl) transition)

end S4Undecidability.Filling

end
