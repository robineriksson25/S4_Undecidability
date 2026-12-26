module

public import S4Undecidability.Monodromy
public import OAI.AlgebraicTopology.AugmentedSingular.LowDegrees

/-!
# Vanishing of first homology for a perfect fundamental group

Adapted from OpenAI's `AugmentedSingular.LowDegrees` (Apache-2.0; see
vendor/OpenAIMath/README.md). Replace simple connectivity in the path
contraction argument by triviality of abelian transport: take the class of
a path chain modulo boundaries, not modulo homotopy.
-/

public section
noncomputable section

namespace S4Undecidability.Monodromy

open OAI.AlgebraicTopology AugmentedSingular AugmentedSingular.Paths
open AugmentedComplex PathDescent LinearMap

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

private abbrev boundaries (X : Type) [TopologicalSpace X] : Submodule R (ChainGroup R X 2) :=
  LinearMap.range (chain R X).d

private def chainTransport (X : Type) [TopologicalSpace X] :
    Transport X (Multiplicative (ChainGroup R X 2 ⧸ boundaries (R := R) X)) where
  read γ := Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain γ))
  const x := congrArg Multiplicative.ofAdd
    ((Submodule.Quotient.mk_eq_zero (boundaries (R := R) X)).mpr (boundary_constant x))
  split γ t := by
    apply congrArg Multiplicative.ofAdd
    exact ((Submodule.Quotient.eq (boundaries (R := R) X)).mpr (splitting γ t)).symm
  square H := by
    apply congrArg Multiplicative.ofAdd
    exact (Submodule.Quotient.eq (boundaries (R := R) X)).mpr (Paths.square H)

variable [PathConnectedSpace X] (b : X) (hb : Perfect (LoopGroup X b))

include hb in
theorem path_difference {x y : X} (p q : Path x y) :
    (chain R X).IsBoundary (basedPathChain p - basedPathChain q) := by
  have ht : (chainTransport (R := R) X).TrivialMonodromy :=
    Transport.TrivialMonodromy.of_base (a := b) (MonoidHom.ext (hb ((chainTransport (R := R) X).rep b)))
  exact (Submodule.Quotient.eq (boundaries (R := R) X)).mp
    (congrArg Multiplicative.toAdd (ht.eval_eq ⟦p⟧ ⟦q⟧))

include hb in
theorem contracted (x : ChainGroup R X 2) :
    (chain R X).IsBoundary (x - pathContraction b ((chain R X).d x)) := by
  refine FaceSystem.mem_of_support (f := .id - pathContraction b ∘ₗ (chain R X).d)
    (L := LinearMap.range (chain R X).d) ?_ x
  intro a
  change (chain R X).IsBoundary (basis a - pathContraction b ((chain R X).d (basis a)))
  obtain ⟨c, rfl⟩ := exists_curve_of_simplex a
  change (chain R X).IsBoundary (pathChain c - pathContraction b ((chain R X).d (pathChain c)))
  rw [boundary_pathChain, map_sub, pathContraction_point, pathContraction_point]
  let P := asPath c
  let A := chosenPath b (c 0)
  let B := chosenPath b (c 1)
  have h := (isBoundary_trans_sub A P (k := R)).add (path_difference b hb (A.trans P) B)
  change (chain R X).IsBoundary (basedPathChain P - (basedPathChain B - basedPathChain A))
  rw [show basedPathChain P - (basedPathChain B - basedPathChain A) =
    basedPathChain A + basedPathChain P - basedPathChain (A.trans P) +
      (basedPathChain (A.trans P) - (basedPathChain B : ChainGroup R X 2)) by abel]
  exact h

include hb in
/-- Degree two of the augmented singular complex is ordinary degree one. -/
theorem first : (chain R X).Vanishes 2 := by
  intro x h
  have hc := contracted b hb x
  rwa [(Cycle.iff_d_eq_zero _).mp h, map_zero, sub_zero] at hc

end S4Undecidability.Monodromy

end
