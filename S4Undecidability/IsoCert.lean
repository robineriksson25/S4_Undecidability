module

public import S4Undecidability.WordMap
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Finite witnesses for presentation isomorphism (Peng §2, certificate (ii))

The checker compares elements in free groups, never in the presented
quotients. A proof for a relation is a list of conjugators, relator slots,
and flags that allow either sign. Completeness is existential: it does not
compute a proof of an arbitrary true equality from the two words alone.
-/

@[expose] public section

namespace S4Undecidability.IsoCert

open WordMap
open FreeGroup (of)
open PresentedGroup (mk)

variable {X Y I J : Type} (R : I → FreeGroup X) (S : J → FreeGroup Y)

abbrev GroupOf := PresentedGroup (Set.range R)
abbrev Step (X I : Type) := Words X × I × Bool
abbrev Proof (X I : Type) := List (Step X I)

def term (d : Step X I) : FreeGroup X :=
  FreeGroup.mk d.1 * (if d.2.2 then R d.2.1 else (R d.2.1)⁻¹) * (FreeGroup.mk d.1)⁻¹

def expand (l : Proof X I) : FreeGroup X := (l.map (term R)).prod

private def flip (d : Step X I) : Step X I := (d.1, d.2.1, !d.2.2)

private theorem invert (l : Proof X I) : expand R (l.map flip).reverse = (expand R l)⁻¹ := by
  have h : term R ∘ flip = (fun z => z⁻¹) ∘ term R := by
    funext d
    rcases d with ⟨w,i,b⟩
    cases b <;> simp [term, flip, mul_assoc]
  rw [expand, List.map_reverse, List.map_map, h, expand, List.prod_inv_reverse, List.map_map]

theorem sound (l : Proof X I) : mk (Set.range R) (expand R l) = 1 := by
  induction l with
  | nil => simp [expand]
  | cons d l ih =>
    have hr : mk (Set.range R) (R d.2.1) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_range_self _)
    change mk _ (term R d * expand R l) = 1
    rw [map_mul, ih, mul_one, term]
    split <;> simp only [map_mul, map_inv, hr, inv_one, mul_one, mul_inv_cancel]

theorem complete {x : FreeGroup X} (hx : mk (Set.range R) x = 1) :
    ∃ l, expand R l = x := by
  rw [PresentedGroup.mk_eq_one_iff, Subgroup.normalClosure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r,⟨i,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    obtain ⟨w⟩ := g
    exact ⟨[(w,i,true)], by rw [expand, List.map_singleton, List.prod_singleton]; rfl⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u ++ v, by simp [expand]⟩
  | inv x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨_, invert R u⟩

def sub (f : X → Words Y) : FreeGroup X →* FreeGroup Y :=
  FreeGroup.lift fun i => FreeGroup.mk (f i)

/-- All data in one direction, including proofs for the round trip. -/
structure Side (X Y I J : Type) where
  images : X → Words Y
  respects : I → Proof Y J
  back : X → Proof X I

def Valid (a : Side X Y I J) (b : Side Y X J I) : Prop :=
  (∀ i, expand S (a.respects i) = sub a.images (R i)) ∧
  (∀ x, expand R (a.back x) = sub b.images (sub a.images (of x)) * (of x)⁻¹)

/-- With finite slot and generator types the proposed evidence can be
checked by free reduction using the actual decidable equality algorithm. -/
instance [Fintype I] [Fintype X] [DecidableEq X] [DecidableEq Y]
    (a : Side X Y I J) (b : Side Y X J I) : Decidable (Valid R S a b) := by
  unfold Valid
  infer_instance

variable {R S} {a : Side X Y I J} {b : Side Y X J I}

private theorem descend (h : Valid R S a b) :
    ∃ f : GroupOf R →* GroupOf S, ∀ w, f (mk (Set.range R) w) = mk (Set.range S) (sub a.images w) := by
  let u := (mk (Set.range S)).comp (sub a.images)
  have he : FreeGroup.lift (fun i => u (of i)) = u := by
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  have hv : ∀ r ∈ Set.range R, FreeGroup.lift (fun i => u (of i)) r = 1 := by
    rintro _ ⟨i,rfl⟩
    rw [he, show u (R i) = mk (Set.range S) (sub a.images (R i)) from rfl, ← h.1, sound]
  refine ⟨PresentedGroup.toGroup hv, fun w => ?_⟩
  exact DFunLike.congr_fun he w

private theorem back_id (h : Valid R S a b) {f : GroupOf R →* GroupOf S}
    {g : GroupOf S →* GroupOf R}
    (hf : ∀ w, f (mk (Set.range R) w) = mk (Set.range S) (sub a.images w))
    (hg : ∀ w, g (mk (Set.range S) w) = mk (Set.range R) (sub b.images w)) :
    Function.LeftInverse g f := by
  have e : g.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    change g (f (mk (Set.range R) (of i))) = mk (Set.range R) (of i)
    rw [hf, hg]
    have hx := sound R (a.back i)
    rw [h.2, map_mul, map_inv, mul_inv_eq_one] at hx
    exact hx
  exact fun x => DFunLike.congr_fun e x

theorem isomorphic (h : Valid R S a b) (k : Valid S R b a) :
    Nonempty (GroupOf R ≃* GroupOf S) := by
  obtain ⟨f,hf⟩ := descend h
  obtain ⟨g,hg⟩ := descend k
  exact ⟨{ toFun := f, invFun := g, left_inv := back_id h hf hg,
           right_inv := back_id k hg hf, map_mul' := map_mul f }⟩

private theorem represent (f : GroupOf R →* GroupOf S) :
    ∃ a : X → Words Y, ∀ w, mk (Set.range S) (sub a w) = f (mk (Set.range R) w) := by
  have gen (i : X) : ∃ l, mk (Set.range S) (FreeGroup.mk l) = f (mk (Set.range R) (of i)) := by
    obtain ⟨⟨l⟩,hl⟩ := PresentedGroup.mk_surjective (Set.range S) (f (mk (Set.range R) (of i)))
    exact ⟨l,hl⟩
  choose a ha using gen
  have he : (mk (Set.range S)).comp (sub a) = f.comp (mk (Set.range R)) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, sub, FreeGroup.lift_apply_of]
    exact ha i
  exact ⟨a, fun w => DFunLike.congr_fun he w⟩

private theorem side_of_equiv (e : GroupOf R ≃* GroupOf S)
    {u : X → Words Y} {v : Y → Words X}
    (hu : ∀ w, mk (Set.range S) (sub u w) = e (mk (Set.range R) w))
    (hv : ∀ w, mk (Set.range R) (sub v w) = e.symm (mk (Set.range S) w)) :
    ∃ a : Side X Y I J, a.images = u ∧
      (∀ i, expand S (a.respects i) = sub u (R i)) ∧
      (∀ x, expand R (a.back x) = sub v (sub u (of x)) * (of x)⁻¹) := by
  have rel (i) : mk (Set.range S) (sub u (R i)) = 1 := by
    rw [hu, PresentedGroup.one_of_mem (Set.mem_range_self i), map_one]
  have round (x) : mk (Set.range R) (sub v (sub u (of x)) * (of x)⁻¹) = 1 := by
    rw [map_mul, hv, hu, MulEquiv.symm_apply_apply, map_inv, mul_inv_cancel]
  choose r hr using fun i => complete S (rel i)
  choose z hz using fun x => complete R (round x)
  exact ⟨⟨u,r,z⟩,rfl,hr,hz⟩

/-- Certificate (ii) is necessary and sufficient, independently of the
complex and its π₁ presentation. No word-problem oracle occurs in Valid. -/
theorem certificate_iff (R : I → FreeGroup X) (S : J → FreeGroup Y) :
    (∃ a b, Valid R S a b ∧ Valid S R b a) ↔ Nonempty (GroupOf R ≃* GroupOf S) := by
  constructor
  · rintro ⟨a,b,h,k⟩
    exact isomorphic h k
  · rintro ⟨e⟩
    obtain ⟨u,hu⟩ := represent e.toMonoidHom
    obtain ⟨v,hv⟩ := represent e.symm.toMonoidHom
    obtain ⟨a,ha,har,hab⟩ := side_of_equiv e hu hv
    obtain ⟨b,hb,hbr,hba⟩ := side_of_equiv e.symm hv hu
    exact ⟨a,b,by rw [Valid, ha, hb]; exact ⟨har,hab⟩,
      by rw [Valid, hb, ha]; exact ⟨hbr,hba⟩⟩

end S4Undecidability.IsoCert
