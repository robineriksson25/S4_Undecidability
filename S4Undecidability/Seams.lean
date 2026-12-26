module

public import S4Undecidability.Attaching

/-!
# The three-seam calculation for a pair of pants

Use the traversal convention of the star-cover theorem. The three loops
go out along one seam and return along the next. This computes a marked
free basis for the surface, not merely an abstract isomorphism. It applies
to any two simply connected open patches meeting in three path components.
Showing that a particular geometric pair of pants carries these patches and
matching the actual cuffs to the displayed loops remain geometric inputs.
-/

public section
noncomputable section

namespace S4Undecidability.Seams

open OAI.AlgebraicTopology.VanKampen Pants
open FreeGroup (of)

inductive Seam
  | a | b | c

open Seam

def mark : Seam → FreeGroup Bool
  | a => 1
  | b => (of false)⁻¹
  | c => (of false * of true)⁻¹

@[expose] def ends : Port → Seam × Seam
  | .first => (a,b)
  | .second => (b,c)
  | .third => (c,a)

variable {M : Type} [TopologicalSpace M] (P : StarCover Unit Seam M)

def leg (i : Seam) := P.stableLetter () i

def cuff (i : Port) := leg P (ends i).1 * (leg P (ends i).2)⁻¹

/-- The reference path cancels: the loop really uses just these two seams. -/
theorem cuff_path (i : Port) :
    toPathClass (cuff P i) = P.connectingPath () (ends i).1 ▷
      (P.connectingPath () (ends i).2).symm := by
  simp [cuff, leg, StarCover.stableLetter, Path.Homotopic.Quotient.trans_assoc]

theorem boundary_relation :
    cuff P .first * cuff P .second * cuff P .third = 1 := by
  simp [cuff, ends, mul_assoc]

private def back : FreeGroup Bool →* Loops M P.basepoint :=
  FreeGroup.lift fun i => if i then cuff P .second else cuff P .first

private theorem back_mark (i : Seam) :
    back P (mark i) = leg P i * (leg P a)⁻¹ := by
  cases i <;> simp [mark, back, cuff, ends, mul_assoc]

/-- Normalize relative to the preferred seam of the cover. This seam
need not be the one labeled a. -/
def code (i : Seam) := mark i * (mark P.preferred)⁻¹

theorem free_basis (hu : SimplyConnectedSpace P.U) (hv : SimplyConnectedSpace (P.V ())) :
    ∃ e : Loops M P.basepoint ≃* FreeGroup Bool,
      ∀ i, e (cuff P i) = (images (Attaching.boundaryLetter i)).1 := by
  have center : Subsingleton P.CenterGroup := inferInstance
  have side (i : Unit) : Subsingleton (P.SideGroup i) := by cases i; infer_instance
  have compat : P.Compatible (1 : P.CenterGroup →* FreeGroup Bool)
      (fun _ => 1) (fun _ => code P) := by
    constructor
    · intro i; simp [code]
    · intro i j x; simp
  obtain ⟨F,⟨_,_,ports⟩,_⟩ := StarCover.mapping compat
  have step (i) : F (leg P i) = code P i := ports () i
  have read (i) : F (cuff P i) = (images (Attaching.boundaryLetter i)).1 := by
    rw [cuff, map_mul, map_inv, step, step, code, code, mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel_left]
    cases i <;> simp [ends, mark, Attaching.boundaryLetter, images]
  have left : (back P).comp F = MonoidHom.id _ := by
    apply StarCover.unique_lift (P := P)
    · apply MonoidHom.ext
      intro x
      rw [center.elim x 1, map_one, map_one]
    · intro i
      apply MonoidHom.ext
      intro x
      rw [(side i).elim x 1, map_one, map_one]
    · rintro ⟨⟩ i
      change back P (F (leg P i)) = leg P i
      have h : leg P P.preferred = 1 := P.stableLetter_preferred ()
      rw [step, code, map_mul, map_inv, back_mark, back_mark, h, one_mul, inv_inv,
        inv_mul_cancel_right]
  have right : F.comp (back P) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [back, read, Attaching.boundaryLetter, images]
  exact ⟨MonoidHom.toMulEquiv F (back P) left right, read⟩

/-- Change the basepoint and the order convention for the product chart. -/
def surface (hu : SimplyConnectedSpace P.U) (hv : SimplyConnectedSpace (P.V ())) (x : M) :
    FundamentalGroup M x ≃* FreeGroup Bool := by
  have := P.connected
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x P.basepoint).trans
    ((MulEquiv.inv' _).trans (free_basis P hu hv).choose)

/-- The §3 group calculation with the free group of the surface derived
from seam data. The remaining peripheral condition relates the actual
overlap charts to the marked angular coordinate maps. -/
theorem filled {Y : Type} [TopologicalSpace Y] (Q : StarCover Port Unit Y)
    (d : Solid.Charts Q) (chart : Q.U ≃ₜ (M × Solid.T))
    (hu : SimplyConnectedSpace P.U) (hv : SimplyConnectedSpace (P.V ()))
    {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q)
    (attach : Attaching.Matches Q d prime hq
      (Solid.center Q chart (surface P hu hv (chart Q.center).1))) :
    Nonempty (FundamentalGroup Y Q.basepoint ≃* Lift.FillingGroup q (Lift.slope q)) :=
  Attaching.group_of_gluing prime hq Q d _ attach

end S4Undecidability.Seams

end
