module

public import OAI.AlgebraicTopology.PathDescent.LocalSections
public import OAI.AlgebraicTopology.PathDescent.Generation
import Mathlib.Tactic.Ring

/-!
# Triviality of rank-one affine monodromy

A perfect fundamental group need not fix an arbitrary discrete fiber. For
a rank-one affine line it does: the slopes form an abelian group, and
after removing the slopes the translations form another abelian group.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Monodromy

open OAI.AlgebraicTopology.PathDescent Equiv

def Perfect (G : Type) [Group G] : Prop :=
  ∀ {A : Type} [CommGroup A] (f : G →* A), ∀ x, f x = 1

variable {R : Type} [CommRing R]

/-- Affine bijections of the coefficient line. Use scaled differences so
that the inverse law needs no division (even over composite residue rings). -/
def affine : Subgroup (Perm R) where
  carrier := {p | ∀ a x y u v : R, p x - p y = a * (p u - p v) ↔ x - y = a * (u - v)}
  one_mem' := by intro a x y u v; rfl
  mul_mem' := by
    intro p q hp hq a x y u v
    exact (hp a (q x) (q y) (q u) (q v)).trans (hq a x y u v)
  inv_mem' := by
    intro p hp a x y u v
    simpa using (hp a (p.symm x) (p.symm y) (p.symm u) (p.symm v)).symm

def rate (p : Perm R) := p 1 - p 0

theorem formula (p : Perm R) (hp : p ∈ affine) (x : R) : p x = rate p * x + p 0 := by
  apply eq_add_of_sub_eq
  rw [mul_comm]
  exact (hp x x 0 1 0).mpr (by simp)

theorem trivial {G : Type} [Group G] (h : Perfect G) (f : G →* Perm R)
    (hf : ∀ x, f x ∈ affine) : f = 1 := by
  let r : G →* R :=
    { toFun x := rate (f x)
      map_one' := by simp [rate]
      map_mul' := by
        intro x y
        rw [map_mul]
        change f x (f y 1) - f x (f y 0) = rate (f x) * (f y 1 - f y 0)
        rw [formula _ (hf x), formula _ (hf x) (f y 0)]
        ring }
  have hr (x) : rate (f x) = 1 :=
    congrArg Units.val (h r.toHomUnits x)
  have he (x) (n) : f x n = n + f x 0 := by rw [formula _ (hf x), hr, one_mul]
  let t : G →* Multiplicative R :=
    { toFun x := Multiplicative.ofAdd (f x 0)
      map_one' := by simp
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        rw [map_mul]
        change f x (f y 0) = f x 0 + f y 0
        rw [he, add_comm] }
  ext x n
  have ht : f x 0 = 0 := congrArg Multiplicative.toAdd (h t x)
  exact (he x n).trans (by rw [ht,add_zero]; rfl)

open Transport LocalTrivializations
open Path.Homotopic.Quotient (trans)

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
  {G : X → Type} {O : X → Set X}

/-- Adapted from OAI PathDescent.LocalSections (Apache 2.0): replace
simple connectivity by affine coordinate changes and perfect π₁. -/
theorem section_of_perfect (D : LocalTrivializations G R O)
    (ha : ∀ i x, D.localCoordinates i x ∈ affine) (b : X) (hb : Perfect (LoopGroup X b))
    (a : G b) : ∃ s : ∀ x, G x, s b = a ∧ ∀ i, ∃ c : R, ∀ x : O i,
      s x.val = D.branch i x c := by
  let T := D.transportData.glued
  have hm : T.TrivialMonodromy := by
    apply TrivialMonodromy.of_base (a := b)
    apply trivial hb
    intro p
    apply T.mem_of_cover (affine (R := R)) D.isOpen D.cover _ (LoopGroup.pathClass p)
    intro i γ
    change (D.transportData.glued.pull (D.transportData.incl i)).read γ ∈ affine
    rw [D.transportData.glued_patch]
    exact (affine (R := R)).mul_mem (affine.inv_mem (ha i (γ 0))) (ha i (γ 1))
  let L (x : X) := T.eval (chosenPathClass x b)
  have hl (i) (x y : O i) :
      L x = ((D.localCoordinates i x)⁻¹ * D.localCoordinates i y) * L y := by
    let : PathConnectedSpace (O i) := isPathConnected_iff_pathConnectedSpace.mp (D.isPathConnected i)
    let P : PathClass x y := chosenPathClass x y
    let Q : PathClass (x : X) y.val := P.map (D.transportData.incl i)
    unfold L
    rw [hm.eval_eq (chosenPathClass x.val b) (trans Q (chosenPathClass y.val b)), Transport.eval_trans]
    exact congrArg (· * L y) ((congrArg (fun (t : Transport (O i) _) => t.eval P)
      (D.transportData.glued_patch i)).trans (eval_coboundary (D.localCoordinates i) P))
  let z (x : X) := L x ((D.fiberEquiv b).symm a)
  refine ⟨fun x => D.fiberEquiv x (z x), ?_, ?_⟩
  · simp [z,L,hm.eval]
  intro i
  obtain ⟨y⟩ := (D.isPathConnected i).nonempty.to_subtype
  refine ⟨D.localCoordinates i y (z y), fun x => ?_⟩
  change D.fiberEquiv x.val (z x.val) = _
  rw [← localCoordinates_eq D i x]
  simp [z, hl i x y]

end S4Undecidability.Monodromy

end
