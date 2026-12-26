module

public import S4Undecidability.PerfectDuality
public import S4Undecidability.Promise
public import OAI.AlgebraicTopology.AugmentedSingular.FourManifold

/-!
# The homology criterion in Peng, Proposition 2.1

Adapted from OpenAI's AugmentedSingular.FourManifold (Apache 2.0).
We cannot use simple connectivity on the negative instances. Instead,
perfectness kills affine monodromy over ℚ and over each ℤ/r. The latter
vanishing is what rules out torsion in integral degree two.
-/

public section
namespace S4Undecidability.Monodromy

open OAI.AlgebraicTopology PathDescent AugmentedSingular AugmentedSingular.LocalHomology
open AugmentedComplex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  (P : EuclideanAtlas X 4) (b : X) (hp : Perfect (LoopGroup X b))
  (e : AugmentedSingular.HasEulerCharacteristic ℚ X 2)

include P hp e in
theorem rational_middle : (chain ℚ X).Vanishes 3 := by
  let l := chain ℚ X
  have V : l.HasEulerCharacteristic (-1) := e
  have h₀ (n) (v : l.Vanishes n) : Module.finrank ℚ (l.H n) = 0 := by
    let _ := vanishes_iff.mp v
    exact Module.finrank_zero_of_subsingleton
  let _ := V.finite 3
  have a : ∀ i ≥ 6, l.Vanishes i := fun i h => vanishes_above_dimension P (by omega)
  have top : Module.finrank ℚ (l.H 5) = 1 :=
    (topRank (R := ℚ) P b hp (by decide)).some.finrank_eq.trans (Module.finrank_self ℚ)
  have W : l.partialEulerSum 5 = -(Module.finrank ℚ (l.H 3) : ℤ) - 1 := by
    repeat rw [partialEulerSum]
    rw [h₀ 0 Suspension.vanishes_augmentation_of_nonempty, h₀ 1 Paths.vanishes_reduced_zero,
      h₀ 2 (first b hp), h₀ 4 (belowTop P b hp (by decide)), top]
    push_cast; ring
  apply vanishes_iff.mpr
  apply (Module.finrank_zero_iff (R := ℚ) (M := l.H 3)).mp
  have q := AugmentedComplex.HasEulerCharacteristic.unique V
    (AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 5) a V.finite)
  rw [W] at q
  omega

include P hp e in
theorem integral_middle : (chain ℤ X).Vanishes 3 :=
  (singular X).integral_vanishing (rational_middle P b hp e)
    (fun _ _ => belowTop P b hp (by decide))

include P hp e in
theorem fourSphere : FourManifold.IntegralHomologySphere X where
  zero := Paths.hom0
  four := topRank P b hp (by decide)
  orientation x := orientation P b hp (by decide) x
  vanishes n h h' := by
    cases n with
    | zero => contradiction
    | succ i =>
      apply (vanishes_iff (A := chain ℤ X) (n := i+2)).mp
      match i with
      | 0 => exact first b hp
      | 1 => exact integral_middle P b hp e
      | 2 => exact belowTop P b hp (by decide)
      | 3 => contradiction
      | j+4 => exact vanishes_above_dimension P (by omega)

omit [T2Space X] [CompactSpace X] [PathConnectedSpace X] in
theorem perfect_six (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)
    (group : Nonempty (FundamentalGroup X b ≃* Six.G R V)) : Perfect (LoopGroup X b) := by
  obtain ⟨g⟩ := group
  let u := g.symm.trans (MulEquiv.inv' _)
  intro A _ φ x
  obtain ⟨y,rfl⟩ := u.surjective x
  exact Six.abelian_image R V (φ.comp u.toMonoidHom) y

include P e in
theorem sixSphere (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)
    (group : Nonempty (FundamentalGroup X b ≃* Six.G R V)) :
    FourManifold.IntegralHomologySphere X :=
  fourSphere P b (perfect_six b R V group) e

end S4Undecidability.Monodromy
