module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# The group change in one surgery (Peng, Proposition 2.1)

The map from the boundary group to the glued-in piece is trivial. Thus
this pushout is *not* an amalgam with injective edge maps. The universal
property suffices, even if the other boundary map also has a kernel.
-/

@[expose] public section

namespace S4Undecidability.KillLoop

open Subgroup Monoid

universe u

variable {C A B P : Type u} [Group C] [Group A] [Group B] [Group P]

/-- Universal property of a binary group pushout, with the two maps into
the ambient group kept explicit so that the equivalence tracks old loops. -/
structure IsPushout (f : C →* A) (g : C →* B) (i : A →* P) (j : B →* P) : Prop where
  agree : ∀ c, i (f c) = j (g c)
  lift : ∀ {T : Type u} [Group T] (a : A →* T) (b : B →* T),
    (∀ c, a (f c) = b (g c)) →
      ∃ h : P →* T, (∀ x, h (i x) = a x) ∧ ∀ y, h (j y) = b y
  hom_ext : ∀ {T : Type u} [Group T] {a b : P →* T},
    (∀ x, a (i x) = b (i x)) → (∀ y, a (j y) = b (j y)) → a = b

/-- A cyclic overlap imposes a single normal generator, even if the
image of that generator is torsion or already trivial. -/
theorem normalClosure_range (f : C →* A) (c : C) (hc : zpowers c = ⊤) :
    normalClosure (Set.range f) = normalClosure {f c} := by
  refine le_antisymm (normalClosure_le_normal ?_) (normalClosure_mono ?_)
  · rintro _ ⟨x,rfl⟩
    obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp (show x ∈ zpowers c by rw [hc]; exact mem_top _)
    rw [map_zpow]
    exact (normalClosure {f c}).zpow_mem (subset_normalClosure rfl) n
  · exact Set.singleton_subset_iff.mpr (Set.mem_range_self c)

namespace IsPushout

variable {f : C →* A} {g : C →* B} {i : A →* P} {j : B →* P} [Subsingleton B]
  (h : IsPushout f g i j)

include h

/-- The old loops descend, and the resulting map has an inverse from the
pushout. Uniqueness on the pushout and surjectivity on the quotient verify
the two composites. -/
theorem exists_quotientEquiv :
    ∃ e : P ≃* A ⧸ normalClosure (Set.range f),
      ∀ x : A, e (i x) = QuotientGroup.mk x := by
  let N := normalClosure (Set.range f)
  let π := QuotientGroup.mk' N
  have hk : N ≤ i.ker := by
    apply normalClosure_le_normal
    rintro _ ⟨c,rfl⟩
    change i (f c) = 1
    rw [h.agree c, Subsingleton.elim (g c) 1, map_one]
  let back := QuotientGroup.lift N i hk
  have kills (c : C) : π (f c) = (1 : B →* A ⧸ N) (g c) :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_range_self c))
  obtain ⟨forth,hf,_⟩ := h.lift π 1 kills
  have left : back.comp forth = MonoidHom.id P := by
    apply h.hom_ext
    · intro x; rw [MonoidHom.comp_apply, hf]; rfl
    · intro y; rw [Subsingleton.elim y 1, map_one, map_one, map_one]
  have right : forth.comp back = MonoidHom.id (A ⧸ N) := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N x
    exact hf a
  exact ⟨MonoidHom.toMulEquiv forth back left right, hf⟩

noncomputable def quotientEquiv : P ≃* A ⧸ normalClosure (Set.range f) :=
  h.exists_quotientEquiv.choose

@[simp] theorem quotientEquiv_apply (x : A) :
    h.quotientEquiv (i x) = QuotientGroup.mk x :=
  h.exists_quotientEquiv.choose_spec x

/-- Circle surgery kills precisely the normal closure of the boundary loop. -/
noncomputable def cyclicEquiv (c : C) (hc : zpowers c = ⊤) :
    P ≃* A ⧸ normalClosure {f c} :=
  h.quotientEquiv.trans (QuotientGroup.quotientMulEquivOfEq (normalClosure_range f c hc))

@[simp] theorem cyclicEquiv_apply (c : C) (hc : zpowers c = ⊤) (x : A) :
    h.cyclicEquiv c hc (i x) = QuotientGroup.mk x := by
  rw [cyclicEquiv, MulEquiv.trans_apply, quotientEquiv_apply, QuotientGroup.quotientMulEquivOfEq_mk]

theorem ker_eq (c : C) (hc : zpowers c = ⊤) : i.ker = normalClosure {f c} := by
  ext x
  rw [MonoidHom.mem_ker, ← (h.cyclicEquiv c hc).injective.eq_iff, map_one,
    cyclicEquiv_apply, QuotientGroup.eq_one_iff]

end IsPushout

section Binary

variable {G : Bool → Type u} [∀ k, Group (G k)] (φ : ∀ k, C →* G k)

/-- The concrete Mathlib construction, indexed by the two pieces. -/
theorem isPushout : IsPushout (φ false) (φ true)
    (PushoutI.of (φ := φ) false) (PushoutI.of (φ := φ) true) where
  agree c := (PushoutI.of_apply_eq_base φ false c).trans
    (PushoutI.of_apply_eq_base φ true c).symm
  lift := by
    intro T _ a b e
    let maps : ∀ k, G k →* T
      | false => a
      | true => b
    have hm : ∀ k, (maps k).comp (φ k) = a.comp (φ false) := by
      rintro (_ | _)
      · rfl
      · exact MonoidHom.ext fun c => (e c).symm
    refine ⟨PushoutI.lift maps _ hm, ?_, ?_⟩
    · intro x; exact PushoutI.lift_of _ _ hm (i := false) x
    · intro y; exact PushoutI.lift_of _ _ hm (i := true) y
  hom_ext := by
    intro T _ a b h₀ h₁
    apply PushoutI.hom_ext_nonempty
    rintro (_ | _)
    · exact MonoidHom.ext h₀
    · exact MonoidHom.ext h₁

noncomputable def pushoutEquiv [Subsingleton (G true)] :
    PushoutI φ ≃* G false ⧸ normalClosure (Set.range (φ false)) :=
  (isPushout φ).quotientEquiv

noncomputable def pushoutCyclicEquiv [Subsingleton (G true)] (c : C) (hc : zpowers c = ⊤) :
    PushoutI φ ≃* G false ⧸ normalClosure {φ false c} :=
  (isPushout φ).cyclicEquiv c hc

end Binary

end S4Undecidability.KillLoop
