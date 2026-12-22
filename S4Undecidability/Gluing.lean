module

public import OAI.AlgebraicTopology.VanKampen.UniversalProperty
public import S4Undecidability.Eliminate
public import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Simultaneous circle surgery using the star-cover van Kampen theorem

We use a cover by a common exterior and disjoint open pieces, with one
path-connected overlap per piece. In the pre-surgery cover the overlap-to-tube
maps on π₁ are bijective. In the post-surgery cover the pieces are simply
connected. No injectivity of the overlap maps into the exterior is needed.

OAI multiplies loops in traversal order, so we use its Loops groups internally
and explicitly invert at the boundary to Mathlib's FundamentalGroup.
-/

public section
noncomputable section

namespace S4Undecidability.Gluing

open OAI.AlgebraicTopology.VanKampen Subgroup

variable {ι X : Type} [TopologicalSpace X] (P : StarCover ι Unit X)

theorem agree (i : ι) (x : P.OverlapGroup i P.preferred) :
    P.fromU (P.left i P.preferred x) = P.fromV i (P.right i P.preferred x) := by
  rw [P.compat, P.stableLetter_preferred, map_one]
  rfl

/-- No stable letters survive when each overlap is connected. -/
theorem extend {G : Type} [Group G] (f : P.CenterGroup →* G) (g : ∀ i, P.SideGroup i →* G)
    (h : ∀ i x, f (P.left i P.preferred x) = g i (P.right i P.preferred x)) :
    ∃ F : Loops X P.basepoint →* G, ∀ x, F (P.fromU x) = f x := by
  have compat : P.Compatible f g (fun _ _ => 1) := by
    refine ⟨fun _ => rfl, ?_⟩
    intro i j
    rw [Subsingleton.elim j P.preferred]
    intro x
    rw [h, map_one]
    rfl
  obtain ⟨F,⟨hu,_,_⟩,_⟩ := StarCover.mapping compat
  exact ⟨F, DFunLike.congr_fun hu⟩

theorem center_ext {G : Type} [Group G]
    (surj : ∀ i, Function.Surjective (P.right i P.preferred))
    {F L : Loops X P.basepoint →* G} (h : ∀ x, F (P.fromU x) = L (P.fromU x)) :
    F = L := by
  apply StarCover.unique_lift (P := P) (MonoidHom.ext h)
  · intro i
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := surj i y
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← agree, h]
  · intro i j
    rw [Subsingleton.elim j P.preferred, P.stableLetter_preferred, map_one, map_one]

/-- Before surgery the center inclusion is an isomorphism. This uses the
isomorphism on the tube side instead of moving general homotopies off cores. -/
theorem exterior_bijective (bij : ∀ i, Function.Bijective (P.right i P.preferred)) :
    Function.Bijective P.fromU := by
  let e (i) := MulEquiv.ofBijective _ (bij i)
  let g (i) := (P.left i P.preferred).comp (e i).symm.toMonoidHom
  have compat (i) (x) : MonoidHom.id _ (P.left i P.preferred x) =
      g i (P.right i P.preferred x) := by
    change P.left i P.preferred x = P.left i P.preferred ((e i).symm (e i x))
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨F,h⟩ := extend P _ _ compat
  have he : P.fromU.comp F = MonoidHom.id _ := by
    apply center_ext P (fun i => (bij i).2)
    intro x; rw [MonoidHom.comp_apply, h]; rfl
  exact ⟨Function.LeftInverse.injective (show Function.LeftInverse F P.fromU from h),
    Function.RightInverse.surjective (show Function.RightInverse F P.fromU from
      fun x => DFunLike.congr_fun he x)⟩

variable {A : Type} [Group A] (e : P.CenterGroup ≃* A) (w : ι → A)

/-- The boundary generators may be chosen with either orientation, and the
choice of base paths is absorbed by conjugacy. -/
@[expose] def Boundaries : Prop :=
  ∀ i, ∃ c : P.OverlapGroup i P.preferred, zpowers c = ⊤ ∧
    IsConj (w i) (e (P.left i P.preferred c))

private theorem kills_iff {G : Type} [Group G] (f : A →* G) (bd : Boundaries P e w) (i : ι) :
    (∀ x, f (e (P.left i P.preferred x)) = 1) ↔ f (w i) = 1 := by
  obtain ⟨c,hc,conj⟩ := bd i
  obtain ⟨a,ha⟩ := isConj_iff.mp conj
  have iff : f (e (P.left i P.preferred c)) = 1 ↔ f (w i) = 1 := by
    rw [← ha, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]
  refine ⟨fun all => iff.mp (all c), ?_⟩
  intro h x
  obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp (show x ∈ zpowers c by rw [hc]; exact mem_top _)
  rw [map_zpow, map_zpow, map_zpow, iff.mpr h, one_zpow]

/-- Post-surgery calculation: the whole group is the simultaneous quotient
by the indicated loops, with the effect on exterior loops specified. -/
theorem filled (triv : ∀ i, Subsingleton (P.SideGroup i)) (bd : Boundaries P e w) :
    ∃ E : Loops X P.basepoint ≃* A ⧸ normalClosure (Set.range w),
      ∀ x, E (P.fromU x) = QuotientGroup.mk (e x) := by
  let N := normalClosure (Set.range w)
  let π := QuotientGroup.mk' N
  let old := P.fromU.comp e.symm.toMonoidHom
  have hk : N ≤ old.ker := by
    apply normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change old (w i) = 1
    apply (kills_iff P e w old bd i).mp
    intro x
    change P.fromU (e.symm (e _)) = 1
    rw [MulEquiv.symm_apply_apply, agree, (triv i).elim (P.right i _ _) 1, map_one]
  let back := QuotientGroup.lift N old hk
  have agree' (i) (x) : (π.comp e.toMonoidHom) (P.left i P.preferred x) =
      (1 : P.SideGroup i →* A ⧸ N) (P.right i P.preferred x) :=
    (kills_iff P e w π bd i).mpr
      ((QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_range_self i))) x
  obtain ⟨out,hout⟩ := extend P (π.comp e.toMonoidHom) (fun _ => 1) agree'
  have left : back.comp out = MonoidHom.id _ := by
    apply center_ext P (fun i y => ⟨1,(triv i).elim _ _⟩)
    intro x
    rw [MonoidHom.comp_apply, hout]
    change P.fromU (e.symm (e x)) = P.fromU x
    rw [MulEquiv.symm_apply_apply]
  have right : out.comp back = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N y
    change out (P.fromU (e.symm a)) = π a
    rw [hout]
    change π (e (e.symm a)) = π a
    rw [MulEquiv.apply_symm_apply]
  exact ⟨MonoidHom.toMulEquiv out back left right, hout⟩

/-- Combining both computations for the six surgery words of §8.
The input identifies the two exteriors on loops, and identifies the initial
group with the free product of the six product groups. -/
theorem six {Y : Type} [TopologicalSpace Y]
    (before : StarCover Six.Idx Unit Y) (after : StarCover Six.Idx Unit X)
    (bij : ∀ i, Function.Bijective (before.right i before.preferred))
    (triv : ∀ i, Subsingleton (after.SideGroup i))
    (outside : after.CenterGroup ≃* before.CenterGroup)
    (start : Loops Y before.basepoint ≃* Eliminate.Start)
    (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)
    (bd : Boundaries after
      (outside.trans ((MulEquiv.ofBijective before.fromU (exterior_bijective before bij)).trans start))
      (Eliminate.surgeryWord R V)) :
    Nonempty (FundamentalGroup X after.basepoint ≃* Six.G R V) := by
  obtain ⟨E,_⟩ := filled after _ _ triv bd
  exact ⟨(MulEquiv.inv' _).trans (E.trans (Eliminate.equivalence R V))⟩

end S4Undecidability.Gluing

end
