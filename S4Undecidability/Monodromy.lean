module

public import OAI.AlgebraicTopology.PathDescent.LocalSections
public import OAI.AlgebraicTopology.PathDescent.Generation
import Mathlib.Tactic.Ring

/-!
# Triviality of integral affine monodromy

A perfect fundamental group need not fix an arbitrary discrete fiber. For
an integral affine line it does: the slopes form an abelian group, and
after removing the slopes the translations form another abelian group.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Monodromy

open OAI.AlgebraicTopology.PathDescent Equiv

def Perfect (G : Type) [Group G] : Prop :=
  ∀ {A : Type} [CommGroup A] (f : G →* A), ∀ x, f x = 1

def affine : Subgroup (Perm ℤ) where
  carrier := {p | ∀ x y, p (x + y) = p x + p y - p 0}
  one_mem' := by intro x y; simp
  mul_mem' := by
    intro p q hp hq x y
    change ∀ a b, p (a + b) = p a + p b - p 0 at hp
    change ∀ a b, q (a + b) = q a + q b - q 0 at hq
    change p (q (x + y)) = p (q x) + p (q y) - p (q 0)
    have h := hp (q (x + y)) (q 0)
    rw [hq, sub_add_cancel, hp] at h
    rw [hq]; omega
  inv_mem' := by
    intro p hp x y
    change ∀ a b, p (a + b) = p a + p b - p 0 at hp
    change p.symm (x + y) = p.symm x + p.symm y - p.symm 0
    rw [eq_sub_iff_add_eq]
    apply p.injective
    rw [hp, hp]
    simp

def rate (p : Perm ℤ) := p 1 - p 0

theorem formula (p : Perm ℤ) (hp : p ∈ affine) (x : ℤ) : p x = rate p * x + p 0 := by
  change ∀ a b, p (a + b) = p a + p b - p 0 at hp
  let l : ℤ →+ ℤ := ⟨⟨fun y => p y - p 0, sub_self _⟩, fun a b => by
    change p (a + b) - p 0 = p a - p 0 + (p b - p 0)
    rw [hp]; ring⟩
  have h := map_zsmul l x 1
  rw [zsmul_eq_mul, mul_one, zsmul_eq_mul, mul_comm] at h
  exact eq_add_of_sub_eq h

theorem trivial {G : Type} [Group G] (h : Perfect G) (f : G →* Perm ℤ)
    (hf : ∀ x, f x ∈ affine) : f = 1 := by
  let r : G →* ℤ :=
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
  let t : G →* Multiplicative ℤ :=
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
theorem section_of_perfect (D : LocalTrivializations G ℤ O)
    (ha : ∀ i x, D.localCoordinates i x ∈ affine) (b : X) (hb : Perfect (LoopGroup X b))
    (a : G b) : ∃ s : ∀ x, G x, s b = a ∧ ∀ i, ∃ c : ℤ, ∀ x : O i,
      s x.val = D.branch i x c := by
  let T := D.transportData.glued
  have hm : T.TrivialMonodromy := by
    apply TrivialMonodromy.of_base (a := b)
    apply trivial hb
    intro p
    apply T.mem_of_cover affine D.isOpen D.cover _ (LoopGroup.pathClass p)
    intro i γ
    change (D.transportData.glued.pull (D.transportData.incl i)).read γ ∈ affine
    rw [D.transportData.glued_patch]
    exact affine.mul_mem (affine.inv_mem (ha i (γ 0))) (ha i (γ 1))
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
