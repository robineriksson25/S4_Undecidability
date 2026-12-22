module

public import S4Undecidability.Spheres
public import S4Undecidability.Summand

/-! # Local π₁ calculations for the two fillings of S¹ × S² (Peng §2)

The boundary of the old tube maps isomorphically on fundamental groups.
The replacement D² × S² has trivial fundamental group. We use the actual
inclusion of the unit sphere into the closed ball for the old tube.
-/

public section
noncomputable section

namespace S4Undecidability.Tube

open Metric OAI.AlgebraicTopology.VanKampen

abbrev Disk (n : ℕ) := ↥(closedBall (0 : Spheres.E n) 1)

theorem disk_contractible (n : ℕ) : ContractibleSpace (Disk n) :=
  (convex_closedBall (0 : Spheres.E n) 1).contractibleSpace
    ⟨0, mem_closedBall_self (by norm_num)⟩

section Product

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- Projection onto the first coordinate forgets a simply connected factor. -/
@[expose] def projection (a : A) (b : B) [SimplyConnectedSpace B] :
    FundamentalGroup (A × B) (a,b) ≃* FundamentalGroup A a := by
  apply MulEquiv.ofBijective (FundamentalGroup.map (ContinuousMap.fst : C(A × B, A)) (a,b))
  constructor
  · intro x y h
    apply (Summand.split a b).injective
    exact Prod.ext (by rw [Summand.split_fst, Summand.split_fst]; exact h) (Subsingleton.elim _ _)
  · intro x
    obtain ⟨p,hp⟩ := (Summand.split a b).surjective (x,1)
    exact ⟨p, by rw [← Summand.split_fst, hp]⟩

theorem map_bijective (a : A) (b : B) [SimplyConnectedSpace B] [SimplyConnectedSpace C]
    (f : C(B,C)) :
    Function.Bijective (FundamentalGroup.map ((ContinuousMap.id A).prodMap f) (a,b)) := by
  let F := FundamentalGroup.map ((ContinuousMap.id A).prodMap f) (a,b)
  have h (p) : projection a (f b) (F p) = projection a b p := by
    apply CategoryTheory.End.ext
    change (p.toPath.map ((ContinuousMap.id A).prodMap f)).map ContinuousMap.fst =
      p.toPath.map ContinuousMap.fst
    rw [← Path.Homotopic.Quotient.map_comp]
    rfl
  constructor
  · intro x y e
    exact (projection a b).injective ((h x).symm.trans
      ((congrArg (projection a (f b)) e).trans (h y)))
  · intro y
    obtain ⟨x,hx⟩ := (projection a b).surjective (projection a (f b) y)
    exact ⟨x, (projection a (f b)).injective ((h x).trans hx)⟩

/-- Compatibility with the arbitrary base paths in a star cover. -/
theorem based_bijective (f : C(A,B)) (x : A) (y : B) (p : Arrow y (f x))
    (h : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (mapBasedLoops f p) := by
  let slide : Loops B (f x) ≃ Loops B y :=
    { toFun := fun z => toLoop (p ▷ toPathClass z ▷ p.symm)
      invFun := fun z => toLoop (p.symm ▷ toPathClass z ▷ p)
      left_inv := by
        intro z; apply toPathClass_injective; simp [Path.Homotopic.Quotient.trans_assoc]
      right_inv := by
        intro z; apply toPathClass_injective; simp [Path.Homotopic.Quotient.trans_assoc] }
  let e := MulEquiv.ofBijective _ h
  exact slide.bijective.comp e.op.bijective

end Product

def sphereInDisk : C(Spheres.Sphere 2, Disk 3) :=
  ⟨fun y => ⟨y.val, sphere_subset_closedBall y.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

variable {p : ℝ}

/-- Before surgery: S¹ × S² → S¹ × D³, including a change of basepoint. -/
theorem old_tube (x : AddCircle p) (y : Spheres.Sphere 2) (z : AddCircle p × Disk 3)
    (path : Arrow z (x,sphereInDisk y)) :
    Function.Bijective (mapBasedLoops (x := (x,y))
      ((ContinuousMap.id (AddCircle p)).prodMap sphereInDisk) path) := by
  have := Spheres.two
  have := disk_contractible 3
  exact based_bijective _ _ _ path (map_bijective x y sphereInDisk)

/-- After surgery: D² × S² is simply connected on loops. -/
theorem new_tube (z : Disk 2 × Spheres.Sphere 2) :
    Subsingleton (Loops (Disk 2 × Spheres.Sphere 2) z) := by
  have := Spheres.two
  have := disk_contractible 2
  have h : Subsingleton (FundamentalGroup (Disk 2 × Spheres.Sphere 2) z) :=
    (projection z.1 z.2).injective.subsingleton
  infer_instance

variable [Fact (0 < p)]

/-- The overlap is infinite cyclic. The choice of inverse generator is harmless. -/
def winding (x : AddCircle p) (y : Spheres.Sphere 2) :
    Loops (AddCircle p × Spheres.Sphere 2) (x,y) ≃* Multiplicative ℤ := by
  have := Spheres.two
  exact (MulEquiv.inv' _).symm.trans ((projection x y).trans (AddCircle.windingNumberIso x))

theorem generator (x : AddCircle p) (y : Spheres.Sphere 2) :
    Subgroup.zpowers ((winding x y).symm (Multiplicative.ofAdd 1)) = ⊤ := by
  apply top_unique
  intro g _
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨(winding x y g).toAdd, (winding x y).injective ?_⟩
  rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul]
  simp

end S4Undecidability.Tube

end
