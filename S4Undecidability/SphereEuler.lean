module

public import S4Undecidability.Puncture
public import OAI.AlgebraicTopology.AugmentedSingular.EulerOpenCover
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Euler characteristics of spheres, necks and replacement tubes

Transfer the augmented singular homology of punctured Euclidean space to
the metric unit sphere by radial coordinates. The Euler sum is indexed by
the number of vertices, so the sphere contribution occurs in slot n+1.
-/

public section
noncomputable section

namespace S4Undecidability.SphereEuler

open OAI.AlgebraicTopology AugmentedSingular Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {e : ℤ}

theorem prod_left [ContractibleSpace Y] (h : HasEulerCharacteristic ℚ X e) :
    HasEulerCharacteristic ℚ (Y × X) e :=
  h.homotopyEquiv (contractible_factor X Y).symm

theorem prod_right [ContractibleSpace Y] (h : HasEulerCharacteristic ℚ X e) :
    HasEulerCharacteristic ℚ (X × Y) e :=
  (prod_left (Y := Y) h).homeomorph (Homeomorph.prodComm Y X)

theorem rank_one {n : ℕ} (h : (chain ℚ X).RankOneAt (n+1)) :
    HasEulerCharacteristic ℚ X (1 + (-1)^n) := by
  let A := chain ℚ X
  have low (j : ℕ) (hj : j ≤ n) : Module.finrank ℚ (A.H j) = 0 := by
    let := AugmentedComplex.vanishes_iff.mp (h.vanishes_elsewhere j (by omega))
    exact Module.finrank_zero_of_subsingleton
  have initial (j : ℕ) (hj : j ≤ n) : A.partialEulerSum j = 0 := by
    induction j with
    | zero => rw [AugmentedComplex.partialEulerSum, low 0 hj]; simp
    | succ i ih =>
      rw [AugmentedComplex.partialEulerSum, ih (by omega), low _ hj]; simp
  have finite (j : ℕ) : FiniteDimensional ℚ (A.H j) := by
    by_cases hj : j = n+1
    · subst j; exact Module.Finite.equiv h.rank_one.some.symm
    let := AugmentedComplex.vanishes_iff.mp (h.vanishes_elsewhere j hj)
    infer_instance
  have a : A.partialEulerSum (n+1) = 1 - (1 + (-1 : ℤ)^n) := by
    rw [AugmentedComplex.partialEulerSum, initial n le_rfl, h.rank_one.some.finrank_eq,
      Module.finrank_self, pow_succ]
    simp
  change A.HasEulerCharacteristic _
  rw [← a]
  exact AugmentedComplex.HasEulerCharacteristic.of_vanishing_above
    (fun j hj => h.vanishes_elsewhere j (by omega)) finite

theorem sphere (n : ℕ) : HasEulerCharacteristic ℚ (Spheres.Sphere n) (1 + (-1)^n) := by
  let := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1,zero_lt_one⟩
  let l : Suspension.EuclideanSpaceModel (n+1) ≃L[ℝ] Spheres.E (n+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Suspension.EuclideanSpaceModel, Spheres.E])
  let p := Suspension.puncturedHomeomorph l.toHomeomorph (x := 0) (y := 0) (map_zero l)
  let g := (p.trans (homeomorphUnitSphereProd (Spheres.E (n+1)))).trans
    (Homeomorph.prodComm _ _)
  apply rank_one
  exact (rankOneAt_iff_of_homotopyEquiv
    (g.toHomotopyEquiv.trans (contractible_factor _ _))).mp Suspension.concentrated_at_origin

theorem two : HasEulerCharacteristic ℚ (Spheres.Sphere 2) 2 := by
  simpa using sphere 2

theorem three : HasEulerCharacteristic ℚ (Spheres.Sphere 3) 0 := by
  simpa using sphere 3

theorem four : HasEulerCharacteristic ℚ (Spheres.Sphere 4) 2 := by
  simpa using sphere 4

theorem new : HasEulerCharacteristic ℚ Collar.New 2 := by
  let := Collar.ball_contractible 2
  exact prod_left two

theorem band : HasEulerCharacteristic ℚ Collar.Band 2 := by
  let := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num⟩
  exact prod_right two

theorem neck : HasEulerCharacteristic ℚ Puncture.Neck 0 := by
  let := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num⟩
  exact prod_right three

end S4Undecidability.SphereEuler

end
