module

public import S4Undecidability.Promise
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The integral homology calculation of Peng, Proposition 2.1

This is the algebra after the fundamental group and Euler characteristic
have been computed. The comparison with H₁, duality and universal coefficients
are inputs, not assertions here about a particular chain or manifold model.
The calculation applies to *every* input, not just the simply connected case.
-/

public section

namespace S4Undecidability.Homology

open Module

variable (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)

theorem abelianization_trivial : Subsingleton (Group.Abelianization (Six.G R V)) := by
  have all (x : Six.G R V) : Group.Abelianization.of x = 1 := by
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, Six.perfect]
    exact Subgroup.mem_top _
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := Group.Abelianization.surjective_of _ x
  obtain ⟨b,rfl⟩ := Group.Abelianization.surjective_of _ y
  exact (all a).trans (all b).symm

/-- Only surjectivity is needed from the comparison with the first homology. -/
theorem first_vanishes {H : Type*} {f : Group.Abelianization (Six.G R V) → H}
    (hf : Function.Surjective f) : Subsingleton H := by
  let _ := abelianization_trivial R V
  exact hf.subsingleton

/-- A finitely generated group of rank zero can have torsion. An injection
into its integral dual rules that out: each integer evaluation of a torsion
element is killed by a nonzero integer, hence is zero. -/
theorem second_vanishes {H : Type*} [AddCommGroup H] [Module.Finite ℤ H]
    (dual : H →ₗ[ℤ] (H →ₗ[ℤ] ℤ)) (inj : Function.Injective dual)
    (rank : finrank ℤ H = 0) : Subsingleton H := by
  apply (subsingleton_iff_forall_eq 0).mpr
  intro x
  obtain ⟨a,ha,hax⟩ := Module.finrank_eq_zero_iff.mp rank x
  apply inj
  rw [map_zero]
  apply LinearMap.ext
  intro y
  have h := congrArg (fun g : H →ₗ[ℤ] ℤ => g y) (congrArg dual hax)
  simp only [map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ha

variable {H₀ H₁ H₂ H₃ H₄ : Type*}
  [AddCommGroup H₀] [AddCommGroup H₁] [AddCommGroup H₂]
  [AddCommGroup H₃] [AddCommGroup H₄]

/-- Alternating ranks in degrees zero through four. The subtraction is
in ℤ, never truncated natural subtraction. -/
noncomputable def euler (H₀ H₁ H₂ H₃ H₄ : Type*) [AddCommGroup H₀] [AddCommGroup H₁]
    [AddCommGroup H₂] [AddCommGroup H₃] [AddCommGroup H₄] : ℤ :=
  (finrank ℤ H₀ : ℤ) - finrank ℤ H₁ + finrank ℤ H₂ - finrank ℤ H₃ + finrank ℤ H₄

theorem euler_rank [Subsingleton H₁] [Subsingleton H₃]
    (h₀ : H₀ ≃ₗ[ℤ] ℤ) (h₄ : H₄ ≃ₗ[ℤ] ℤ)
    (chi : euler H₀ H₁ H₂ H₃ H₄ = 2) : finrank ℤ H₂ = 0 := by
  rw [euler, h₀.finrank_eq, h₄.finrank_eq, Module.finrank_self,
    Module.finrank_zero_of_subsingleton (M := H₁),
    Module.finrank_zero_of_subsingleton (M := H₃)] at chi
  omega

/-- The duality and universal coefficient identifications need only be
provided after H₁ vanishes; no torsion-freeness of H₂ is assumed. -/
theorem middle_vanishes [Module.Finite ℤ H₂]
    (h₀ : H₀ ≃ₗ[ℤ] ℤ) (h₄ : H₄ ≃ₗ[ℤ] ℤ)
    {f : Group.Abelianization (Six.G R V) → H₁} (hf : Function.Surjective f)
    (d₃ : Subsingleton H₁ → Nonempty (H₃ ≃ₗ[ℤ] (H₁ →ₗ[ℤ] ℤ)))
    (d₂ : Subsingleton H₁ → Nonempty (H₂ ≃ₗ[ℤ] (H₂ →ₗ[ℤ] ℤ)))
    (chi : euler H₀ H₁ H₂ H₃ H₄ = 2) :
    Subsingleton H₁ ∧ Subsingleton H₂ ∧ Subsingleton H₃ := by
  have h₁ := first_vanishes R V hf
  obtain ⟨e₃⟩ := d₃ h₁
  obtain ⟨e₂⟩ := d₂ h₁
  have h₃ : Subsingleton H₃ := e₃.injective.subsingleton
  exact ⟨h₁, second_vanishes e₂.toLinearMap e₂.injective (euler_rank h₀ h₄ chi), h₃⟩

end S4Undecidability.Homology
