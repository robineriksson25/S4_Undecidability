module

public import S4Undecidability.Factors
public import S4Undecidability.Intersection

/-!
# Affine symmetries of Peng's amalgam (§7.3)

First construct automorphisms of the product of free groups. An affine change
of indices permutes the factors and carries the orbit subgroup onto itself.
Acting simultaneously on each copy, together with a slice permutation, then
gives an automorphism of the full amalgam.
-/

@[expose] public section

namespace S4Undecidability.Symmetry

open Factors Slices Intersection

/-- Substitution by an affine permutation of the primary indices. -/
def renameHom (a : Primaryˣ) (b : Primary) : L →* L :=
  Factors.lift (fun u => project (FreeGroup.of (a.val * u + b))) (by
    intro u v h
    rw [project_of, project_of]
    apply Pi.mulSingle_commute
    rw [map_add, map_add, map_mul, map_mul]
    exact fun he => h ((a.isUnit.map residue).mul_left_cancel (add_right_cancel he)))

theorem renameHom_project (a : Primaryˣ) (b : Primary) (w : FreeGroup Primary) :
    renameHom a b (project w) = project (FreeGroup.map (fun u => a.val * u + b) w) := by
  rw [renameHom, lift_project]
  have h : FreeGroup.lift (fun u => project (FreeGroup.of (a.val * u + b))) =
      project.comp (FreeGroup.map (fun u => a.val * u + b)) := by
    apply FreeGroup.ext_hom
    intro u
    rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.map.of]
  exact DFunLike.congr_fun h w

theorem renameHom_comp (a : Primaryˣ) (b : Primary) (c : Primaryˣ) (d : Primary) (x : L) :
    renameHom c d (renameHom a b x) = renameHom (c * a) (c.val * b + d) x := by
  obtain ⟨w, rfl⟩ := project_surjective x
  simp only [renameHom_project, FreeGroup.map.comp, Function.comp_def, Units.val_mul, mul_add,
    mul_assoc, add_assoc]

@[simp] theorem renameHom_id (x : L) : renameHom 1 0 x = x := by
  obtain ⟨w, rfl⟩ := project_surjective x
  simp [renameHom_project]

/-- The inverse affine map has linear coefficient a⁻¹ and offset −a⁻¹b. -/
def rename (a : Primaryˣ) (b : Primary) : MulAut L where
  toFun := renameHom a b
  invFun := renameHom a⁻¹ (-((a⁻¹).val * b))
  left_inv x := by rw [renameHom_comp]; simp
  right_inv x := by rw [renameHom_comp]; simp [← mul_assoc]
  map_mul' := map_mul _

theorem rename_project (a : Primaryˣ) (b : Primary) (w : FreeGroup Primary) :
    rename a b (project w) = project (FreeGroup.map (fun u => a.val * u + b) w) :=
  renameHom_project a b w

theorem rename_trans (a : Primaryˣ) (b : Primary) (c : Primaryˣ) (d : Primary) :
    (rename a b).trans (rename c d) = rename (c * a) (c.val * b + d) :=
  MulEquiv.ext (renameHom_comp a b c d)

variable (W : FreeGroup Primary)

/-- The image of each orbit generator is another generator. No normality
of Z is needed. -/
theorem renameHom_mem (a : Primaryˣ) (b : Primary) {x : L} (hx : x ∈ Z W) :
    renameHom a b x ∈ Z W := by
  have h : Z W ≤ (Z W).comap (renameHom a b) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨c, hc, d, rfl⟩
    change renameHom a b _ ∈ Subgroup.closure (orbit W)
    apply Subgroup.subset_closure
    refine ⟨a.val * c, a.isUnit.mul hc, a.val * d + b, ?_⟩
    simp only [renameHom_project, FreeGroup.map.comp, Function.comp_def, mul_add, mul_assoc,
      add_assoc]
  exact h hx

theorem rename_mem_iff (a : Primaryˣ) (b : Primary) (x : L) :
    rename a b x ∈ Z W ↔ x ∈ Z W := by
  refine ⟨fun hx => ?_, renameHom_mem W a b⟩
  have h : (rename a b).symm (rename a b x) ∈ Z W :=
    renameHom_mem W a⁻¹ (-((a⁻¹).val * b)) hx
  rwa [MulEquiv.symm_apply_apply] at h

/-- The actual five-fold amalgam in Lemma 7.2. -/
abbrev J := Amalgam Slice (Z W)

/-- The image of a primary letter in one copy of the direct product. -/
def gen (u : Primary) (i : Slice) : J W := slice (Z W) i (project (FreeGroup.of u))

/-- It suffices to check homomorphisms on the indexed generators. -/
theorem hom_ext {G : Type*} [Group G] {f g : J W →* G}
    (h : ∀ u i, f (gen W u i) = g (gen W u i)) : f = g := by
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  have he : (f.comp (slice (Z W) i)).comp project =
      (g.comp (slice (Z W) i)).comp project := FreeGroup.ext_hom _ _ (fun u => h u i)
  apply MonoidHom.ext
  intro x
  obtain ⟨w, rfl⟩ := project_surjective x
  exact DFunLike.congr_fun he w

/-- These automorphisms represent *right* conjugation by τ and σ respectively. -/
def tau : MulAut (J W) :=
  relabel (Z W) (rename 1 1) (rename_mem_iff W 1 1) (Equiv.addRight 1)

def sigma : MulAut (J W) :=
  relabel (Z W) (rename two 0) (rename_mem_iff W two 0)
    (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)).mulLeft

theorem tau_gen (u : Primary) (i : Slice) : tau W (gen W u i) = gen W (u + 1) (i + 1) := by
  unfold gen tau
  rw [relabel_slice, rename_project, FreeGroup.map.of, Units.val_one, one_mul]
  rfl

theorem sigma_gen (u : Primary) (i : Slice) :
    sigma W (gen W u i) = gen W (2 * u) (2 * i) := by
  unfold gen sigma
  rw [relabel_slice, rename_project, FreeGroup.map.of, two_val, add_zero]
  rfl

theorem tau_pow_gen (n : ℕ) (u : Primary) (i : Slice) :
    (tau W ^ n) (gen W u i) = gen W (u + n) (i + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, tau_gen]; simp [add_assoc]

theorem tau_pow_of_zero (n : ℕ) (hp : (n : Primary) = 0) (hs : (n : Slice) = 0) :
    tau W ^ n = 1 := by
  apply MulEquiv.toMonoidHom_injective
  apply hom_ext W
  intro u i
  change (tau W ^ n) (gen W u i) = gen W u i
  rw [tau_pow_gen, hp, hs, add_zero, add_zero]

theorem tau_pow : tau W ^ 160205 = 1 :=
  tau_pow_of_zero W 160205 ((ZMod.natCast_eq_zero_iff _ _).mpr (by decide))
    ((ZMod.natCast_eq_zero_iff _ _).mpr (by decide))

private theorem shift_double (t d : MulAut (J W))
    (ht : ∀ u i, t (gen W u i) = gen W (u + 1) (i + 1))
    (hd : ∀ u i, d (gen W u i) = gen W (2 * u) (2 * i)) :
    d * t * d⁻¹ = t ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul, pow_two]
  apply MulEquiv.toMonoidHom_injective
  apply hom_ext W
  intro u i
  change d (t (gen W u i)) = t (t (d (gen W u i)))
  rw [ht, hd, hd, ht, ht]
  simp only [mul_add, mul_one, add_assoc, one_add_one_eq_two]

/-- Applying σ⁻¹, then τ, then σ adds two to each index. -/
theorem sigma_tau : sigma W * tau W * (sigma W)⁻¹ = tau W ^ 2 :=
  shift_double W (tau W) (sigma W) (tau_gen W) (sigma_gen W)

end S4Undecidability.Symmetry
