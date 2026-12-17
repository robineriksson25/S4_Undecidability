module

public import S4Undecidability.Affine
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The product of free factors in Peng (6.3) and Lemma 7.1

Work first on free words: cross-factor commutation is a *conclusion* of the
third relator, not a hypothesis on the quotient used to evaluate it.
-/

@[expose] public section

namespace S4Undecidability.Factors

open Slices

abbrev Fiber (r : ZMod 179) := {u : Primary // residue u = r}

/-- The direct product L of the 179 free groups, not a free group on all letters. -/
abbrev L := ∀ r : ZMod 179, FreeGroup (Fiber r)

/-- Place each free letter in exactly its own residue class. -/
def project : FreeGroup Primary →* L :=
  FreeGroup.lift fun u =>
    Pi.mulSingle (residue u) (FreeGroup.of (⟨u, rfl⟩ : Fiber (residue u)))

@[simp] theorem project_of (u : Primary) :
    project (FreeGroup.of u) =
      Pi.mulSingle (residue u) (FreeGroup.of (⟨u, rfl⟩ : Fiber (residue u))) :=
  FreeGroup.lift_apply_of

/-- An arbitrary word in a single factor gives just that coordinate. -/
theorem project_fiber (r : ZMod 179) (w : FreeGroup (Fiber r)) :
    project (FreeGroup.map Subtype.val w) = Pi.mulSingle r w := by
  have he : project.comp (FreeGroup.map (@Subtype.val Primary (fun u => residue u = r))) =
      MonoidHom.mulSingle (fun s => FreeGroup (Fiber s)) r := by
    apply FreeGroup.ext_hom
    rintro ⟨u, rfl⟩
    simp
  exact DFunLike.congr_fun he w

/-- Every tuple is represented by a free word; multiply its finitely many coordinates. -/
theorem project_surjective : Function.Surjective project := by
  intro x
  change x ∈ project.range
  rw [← Finset.noncommProd_mulSingle x]
  refine Subgroup.noncommProd_mem _ _ ?_
  intro r _
  exact ⟨_, project_fiber r (x r)⟩

/-- The affine orbit in the direct product (6.4). -/
def orbit (W : FreeGroup Primary) : Set L :=
  {x | ∃ α : Primary, IsUnit α ∧ ∃ β : Primary,
    x = project (FreeGroup.map (fun u => α * u + β) W)}

def Z (W : FreeGroup Primary) : Subgroup L := Subgroup.closure (orbit W)

theorem project_mem (W : FreeGroup Primary) : project W ∈ Z W := by
  apply Subgroup.subset_closure
  exact ⟨1, isUnit_one, 0, by simp⟩

section Lift

variable {G : Type*} [Group G] (f : Primary → G)

def factor (r : ZMod 179) : FreeGroup (Fiber r) →* G :=
  FreeGroup.lift fun u => f u

/-- Commutation on generators implies commutation on the entire factors. -/
theorem pairwise_factor
    (hc : ∀ u v, residue u ≠ residue v → Commute (f u) (f v)) :
    Pairwise (fun r t => ∀ x y, Commute (factor f r x) (factor f t y)) := by
  intro r t hrt x y
  induction x with
  | one => rw [map_one]; exact Commute.one_left _
  | inv_of u ih => rw [map_inv]; exact ih.inv_left
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | of u =>
    induction y with
    | one => rw [map_one]; exact Commute.one_right _
    | inv_of v ih => rw [map_inv]; exact ih.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | of v =>
      simp only [factor, FreeGroup.lift_apply_of]
      exact hc u v (by rw [u.property, v.property]; exact hrt)

/-- Descend a substitution on all letters along the direct-product projection. -/
def lift (hc : ∀ u v, residue u ≠ residue v → Commute (f u) (f v)) : L →* G :=
  MonoidHom.noncommPiCoprod (factor f) (pairwise_factor f hc)

theorem lift_project (hc : ∀ u v, residue u ≠ residue v → Commute (f u) (f v))
    (w : FreeGroup Primary) : lift f hc (project w) = FreeGroup.lift f w := by
  have he : (lift f hc).comp project = FreeGroup.lift f := by
    apply FreeGroup.ext_hom
    intro u
    simp only [MonoidHom.comp_apply, project_of, lift, MonoidHom.noncommPiCoprod_mulSingle]
    simp [factor]
  exact DFunLike.congr_fun he w

end Lift

section Substitution

variable {G : Type*} [Group G] (b s : G) (h : Affine.Relations b s)
  {W : FreeGroup Primary} (hR : Affine.relator b s W = 1)

/-- The substitutions ιᵢ of Lemma 7.1, built from the three relations. -/
def subst (i : Slice) : L →* G :=
  lift (fun u => Affine.letter b s u i) (fun _ _ huv => Affine.cross b s h hR huv i)

@[simp] theorem subst_project (i : Slice) (w : FreeGroup Primary) :
    subst b s h hR i (project w) = Affine.eval b s i w :=
  lift_project _ _ _

/-- The substitutions agree on Z, not merely on the single defining word. -/
theorem agree (i j : Slice) (z : L) (hz : z ∈ Z W) :
    subst b s h hR i z = subst b s h hR j z := by
  refine MonoidHom.eqOn_closure (s := orbit W) (f := subst b s h hR i)
    (g := subst b s h hR j) ?_ hz
  rintro _ ⟨α, hα, β, rfl⟩
  rw [subst_project, subst_project]
  exact Affine.agree b s h hR hα β i j

end Substitution

end S4Undecidability.Factors
