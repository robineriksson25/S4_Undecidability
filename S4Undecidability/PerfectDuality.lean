module

public import S4Undecidability.IntegralStalk
public import S4Undecidability.PerfectH1

/-!
# Integral homology of closed three-manifolds with perfect fundamental group

Adapted from openai/math's LocalOrientations, TopDegree and FourManifold
(Apache 2.0; see vendor/OpenAIMath/README.md). The extension step now uses
rank-one affine monodromy, not simple connectivity. The orientation is given
by a global class restricting to a generator at every point.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Monodromy

open OAI.AlgebraicTopology PathDescent AugmentedComplex AugmentedComplex.Subcomplex
open AugmentedSingular AugmentedSingular.LocalHomology Set Function

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  {m : ℕ} (P : EuclideanAtlas X m) (base : X) (hp : Perfect (LoopGroup X base))
include P hp

theorem extend {z : ChainGroup R X m} (h : (chain R X).Cycle z) (b : X)
    (w : PrimitiveTorsor {b} z) :
    ∃ a : PrimitiveTorsor Set.univ z, toLocalHomology (Set.mem_univ b) a = w := by
  have hb : Perfect (LoopGroup X b) := by
    intro A _ f x
    let d := changeBasepoint (chosenPathClass b base)
    obtain ⟨y,rfl⟩ := d.surjective x
    exact hp (f.comp d.toMonoidHom) y
  obtain ⟨s, e, F⟩ := section_of_perfect (P.sectionGerms z h) (affine_germs P h) b hb w
  have Q : Section.RepresentableOn s Set.univ := Section.represented_globally s P (fun x => by
    obtain ⟨c, P'⟩ := F x
    refine ⟨restrictClass (P.patch_subset _) _ ((P.orientationPatch x).primitiveEquiv h c), fun y hy => ?_⟩
    exact (P' ⟨y, hy⟩).trans (toStalk_restrictClass (hx := hy) _ _).symm)
  exact ⟨Q.choose, (Q.choose_spec b (Set.mem_univ b)).symm.trans e⟩

lemma belowTop (e : 0 < m) : (chain R X).Vanishes m := by
  intro z h
  let x := Classical.arbitrary X
  let L := (EuclideanAtlas.orientationPatch P x (k := R)).primitiveEquiv h 0
  obtain ⟨a, _⟩ := extend P base hp h x
    (toLocalHomology (P.patch_subset x (P.mem_openPatch x)) L)
  obtain ⟨b, B, rfl⟩ := exists_primitiveClass a
  exact boundary_of_relative_empty e (relativeBoundary_iff_exists_primitive.mpr ⟨b, B⟩)

theorem topRestriction (x : X) : Bijective
    ((restrictionMap (k := R) (subset_univ {x})).homologyMap (m+1)) := by
  refine ⟨(restrictionMap _).injective_iff.mpr ?_, fun e =>?_⟩
  · intro e E h
    obtain ⟨z, rfl⟩ := (awayFrom R Set.univ).exists_lift e
    exact isBoundary_of_one_stalk P (x := x) E (by omega) h
  obtain ⟨a, h⟩ := extend P base hp Cycle.zero x ((zeroTorsorEquiv (k := R) {x}).symm e)
  exact ⟨zeroTorsorEquiv Set.univ a, (zeroTorsorEquiv_restrictClass ..).symm.trans
    ((congrArg (zeroTorsorEquiv (k := R) {x}) h).trans (Equiv.apply_symm_apply ..))⟩

lemma orientation (e : 0 < m) (x : X) : Bijective
    ((awayFrom R {x}).quotientMap.homologyMap (m+1)) := by
  have h : (awayFrom R {x}).quotientMap =
     (relativeToEmpty (k := R) X).compose (restrictionMap (subset_univ {x})) :=
    Hom.ext _ _ fun _ _ => rfl
  rw [h, Hom.homologyMap_comp]
  exact (topRestriction (R := R) P base hp x).comp (bijective_relativeToEmpty (by omega))

theorem topRank (e : 0 < m) : Nonempty (augmentedHomology R X (m+1) ≃ₗ[R] R) := by
  let x := Classical.arbitrary X
  exact ((Frame.hasLocalOrientationModule P (k := R) x).rank_one).map
    (fun L => (Hom.equiv _ (orientation (R := R) P base hp e x)).trans L)

structure OrientedHomologySphere (X : Type) [TopologicalSpace X] : Prop where
  zero : Nonempty (homology ℤ X 0 ≃ₗ[ℤ] ℤ)
  three : Nonempty (homology ℤ X 3 ≃ₗ[ℤ] ℤ)
  vanishes : ∀ n, n ≠ 0 → n ≠ 3 → Subsingleton (homology ℤ X n)
  orientation (p : X) : Bijective (show homology ℤ X 3 → (relativeComplex ℤ {p}).H 4
    from (awayFrom ℤ {p}).quotientMap.homologyMap 4)

omit P in
theorem sphere (atlas : EuclideanAtlas X 3) : OrientedHomologySphere X where
  zero := Paths.hom0
  three := topRank atlas base hp (by decide)
  orientation p := orientation atlas base hp (by decide) p
  vanishes n h h' := by
    cases n with
    | zero => contradiction
    | succ i =>
      apply (vanishes_iff (A := chain ℤ X) (n := i+2)).mp
      match i with
      | 0 => exact first base hp
      | 1 => exact belowTop atlas base hp (by decide)
      | 2 => contradiction
      | j+3 => exact vanishes_above_dimension atlas (by omega)

end S4Undecidability.Monodromy

end
