module

public import S4Undecidability.Oriented

/-!
# The boundary tori in the marked surface times a circle

Read both coordinates in traversal order. The access path in the surface
can be nontrivial, whereas its projection to the fiber is constant.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Peripheral

open Solid Plane Pants Oriented OAI.AlgebraicTopology.VanKampen

abbrev Base := Surface × T
abbrev origin : Base := (cover.basepoint, 0)

def torus (i : Port) : C(Attaching.Torus, Base) :=
  (around i).prodMap (ContinuousMap.id T)

def access (i : Port) : Arrow origin (torus i 0) :=
  Path.Homotopic.prod (lead i) (.refl 0)

def boundaryLoop (i : Port) (p : Path (0 : Attaching.Torus) 0) : Loops Base origin :=
  mapBasedLoops (torus i) (access i) (toLoop ⟦p⟧)

/-- Split a loop without reversing either of the two paths. -/
def split : Loops Base origin ≃* Loops Surface cover.basepoint × Loops T 0 where
  toFun z := (toLoop (Path.Homotopic.projLeft (toPathClass z)),
    toLoop (Path.Homotopic.projRight (toPathClass z)))
  invFun z := toLoop (Path.Homotopic.prod (toPathClass z.1) (toPathClass z.2))
  left_inv z := congrArg toLoop (Path.Homotopic.prod_projLeft_projRight (toPathClass z))
  right_inv z := by
    simp only [toPathClass_toLoop, Path.Homotopic.projLeft_prod,
      Path.Homotopic.projRight_prod, toLoop_toPathClass]
  map_mul' x y := by
    apply Prod.ext <;> simp only [Prod.fst_mul, Prod.snd_mul, toPathClass_mul,
      Path.Homotopic.projLeft, Path.Homotopic.projRight, map_trans, toLoop_trans]

theorem split_boundary (i : Port) (p : Path (0 : Attaching.Torus) 0) :
    split (boundaryLoop i p) =
      (includeCircle i (toLoop ⟦p.map continuous_fst⟧), toLoop ⟦p.map continuous_snd⟧) := by
  have hl : (access i).map ContinuousMap.fst = lead i :=
    Path.Homotopic.projLeft_prod _ _
  have hr : (access i).map ContinuousMap.snd = .refl (0 : T) :=
    Path.Homotopic.projRight_prod _ _
  apply Prod.ext
  · apply toPathClass_injective
    change (toPathClass (boundaryLoop i p)).map ContinuousMap.fst = _
    rw [boundaryLoop, toPathClass_mapBasedLoops, map_trans, map_trans, map_rev, hl]
    rfl
  · apply toPathClass_injective
    change (toPathClass (boundaryLoop i p)).map ContinuousMap.snd = _
    erw [boundaryLoop, toPathClass_mapBasedLoops, map_trans, map_trans, map_rev, hr,
      rev_refl, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
    rfl

def marking : Loops Base origin ≃* Pants.Product :=
  split.trans (marked_windings.choose.prodCongr degree)

/-- A single marking works simultaneously for every loop on all three tori. -/
theorem read_boundary (i : Port) (p : Path (0 : Attaching.Torus) 0) :
    marking (boundaryLoop i p) = Attaching.peripheral i (Attaching.windingPair p) := by
  rw [marking, MulEquiv.trans_apply, split_boundary]
  change (marked_windings.choose (includeCircle i (toLoop ⟦p.map continuous_fst⟧)),
    degree (toLoop ⟦p.map continuous_snd⟧)) = _
  rw [marked_windings.choose_spec]
  change ((images (Attaching.boundaryLetter i)).1 ^ (Attaching.windingPair p).1,
    Multiplicative.ofAdd (Attaching.windingPair p).2) = _
  cases i <;> simp [Attaching.peripheral, Attaching.boundaryLetter, images, ← ofAdd_zsmul]

end S4Undecidability.Peripheral

end
