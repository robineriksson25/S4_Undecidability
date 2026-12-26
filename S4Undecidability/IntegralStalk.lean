module

public import S4Undecidability.Monodromy
public import OAI.AlgebraicTopology.AugmentedSingular.TopDegree

/-!
# Extending local primitives for perfect fundamental groups

Following OAI's LocalOrientations and TopDegree (Apache 2.0), but replacing
simple connectivity by the perfectness argument for integral affine torsors.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Monodromy

open OAI.AlgebraicTopology PathDescent AugmentedComplex AugmentedComplex.Subcomplex
open AugmentedSingular AugmentedSingular.LocalHomology Set

variable {X : Type} [TopologicalSpace X] {n : ℕ} {K : Set X}
  {z : ChainGroup ℤ X n} {a b : ChainGroup ℤ X (n+1)}

theorem change_anchor (ha : IsPrimitive K z a) (hb : IsPrimitive K z b)
    (x y : PrimitiveTorsor K z) :
    primitiveEquivHomology ha x - primitiveEquivHomology ha y =
    primitiveEquivHomology hb x - primitiveEquivHomology hb y := by
  obtain ⟨u,hu,rfl⟩ := exists_primitiveClass x
  obtain ⟨v,hv,rfl⟩ := exists_primitiveClass y
  simp only [primitiveEquiv_apply, ← relativeClass_sub]
  apply (relativeClass_eq ..).mpr
  rw [show (u-a-(v-a))-(u-b-(v-b)) = 0 by abel]
  exact RelativeBoundary.of IsBoundary.zero

variable [T2Space X]

theorem preserves (P : EuclideanAtlas X n) (hz : (chain ℤ X).Cycle z) (i : X)
    (x : P.openPatch i) (ha : IsPrimitive {x.val} z a) (r s t u : ℤ) :
    let f := (P.sectionGerms z hz).branch i x
    let g := primitiveEquivHomology ha
    g (f r) - g (f s) = g (f t) - g (f u) ↔ r - s = t - u := by
  let H : OrientationPatch ℤ n (P.closedPatch i) := P.orientationPatch i
  have Q : ∃ w, IsPrimitive (P.closedPatch i) z w :=
    relativeBoundary_iff_exists_primitive.mp (H.local_rank_one.vanishes_elsewhere n
      (by omega) ((awayFrom ℤ _).quotientMap.f z) (RelativeCycle.of hz))
  let e := Nonempty.some H.local_rank_one.rank_one
  let j := primitiveEquivHomology Q.choose_spec
  let p := singleton_subset_iff.mpr (P.patch_subset i x.property)
  let f := fun v => restrictClass p z (j.symm (e.symm v))
  let g := primitiveEquivHomology ha
  change g (f r) - g (f s) = g (f t) - g (f u) ↔ _
  have diff (v w : ℤ) : g (f v) - g (f w) =
      (restrictionMap p).homologyMap (n+1) (e.symm (v-w)) := by
    rw [show g = primitiveEquivHomology ha from rfl, change_anchor ha (Q.choose_spec.trim p)]
    unfold f
    rw [primitiveEquiv_restrict, primitiveEquiv_restrict]
    change (restrictionMap p).homologyMap (n+1) (j (j.symm (e.symm v))) -
      (restrictionMap p).homologyMap (n+1) (j (j.symm (e.symm w))) = _
    rw [j.apply_symm_apply, j.apply_symm_apply, map_sub, map_sub]
  rw [diff, diff, (H.stalk_iso x.val (P.patch_subset i x.property) (n+1)).injective.eq_iff,
    e.symm.injective.eq_iff]

theorem affine_germs (P : EuclideanAtlas X n) (hz : (chain ℤ X).Cycle z) (i : X)
    (x : P.openPatch i) : (P.sectionGerms z hz).localCoordinates i x ∈ affine := by
  let D := P.sectionGerms z hz
  let f := D.localCoordinates i x
  obtain ⟨a,ha,_⟩ := exists_primitiveClass (D.fiberEquiv x.val 0)
  intro r s
  change f (r+s) = f r + f s - f 0
  suffices f (r+s) - f r = f s - f 0 by omega
  apply (preserves P hz i x ha _ _ _ _).mp
  change primitiveEquivHomology ha (D.branch i x (D.localCoordinates i x (r+s))) -
    primitiveEquivHomology ha (D.branch i x (D.localCoordinates i x r)) =
    primitiveEquivHomology ha (D.branch i x (D.localCoordinates i x s)) -
    primitiveEquivHomology ha (D.branch i x (D.localCoordinates i x 0))
  simp only [D.localCoordinates_eq]
  exact (preserves P hz _ ⟨x.val,(D.cover x.val).choose_spec⟩ ha (r+s) r s 0).mpr (by omega)

end S4Undecidability.Monodromy

end
