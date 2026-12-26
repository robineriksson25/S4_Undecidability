module

public import S4Undecidability.FilledSpace
public import S4Undecidability.Action
public import S4Undecidability.Monodromy

/-!
# The group conclusions of Lemma 3.1 on the actual filling space

Transport the presentation calculation to the fundamental group. For
monodromy, also give perfectness in the opposite (path-traversal) convention.
-/

@[expose] public section

namespace S4Undecidability.FilledSpace

open Attaching Subgroup OAI.AlgebraicTopology.PathDescent

/-- Generation is ordinary subgroup generation, not just normal generation.
For the last assertion, centrality is required only inside the image. -/
def Vertex (q : ℕ) (H : Type) [Group H] : Prop :=
  ∃ h k : H, closure ({h,k} : Set H) = ⊤ ∧ ¬IsOfFinOrder h ∧
    h ^ q ∈ center H ∧ closure (Set.range (Surgery.difference h k)) = ⊤ ∧
    ∀ {G : Type} [Group G] (φ : H →* G), (∀ x, Commute (φ h) (φ x)) → ∀ x, φ x = 1

private theorem transfer {H K : Type} [Group H] [Group K] {q : ℕ} {β : ℤ}
    {h k l f : H} (Y : Surgery.Filling h k l f q β) (e : H ≃* K) :
    Surgery.Filling (e h) (e k) (e l) (e f) q β := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Y.sign⟩
  · have eq := congrArg (Subgroup.map e.toMonoidHom) Y.generators
    rw [MonoidHom.map_closure, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr e.surjective, Set.image_pair] at eq
    exact eq
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (Y.central y).map e.toMonoidHom
  · rw [← map_pow, Y.square]
  · rw [← map_pow, Y.cube, map_inv]
  · rw [← map_pow, Y.fiber, map_zpow]
  · rw [← map_mul, ← map_mul, Y.boundary, map_one]

variable {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q)

theorem vertex : Vertex q (FundamentalGroup (Space (filling prime hq))
    (cover (filling prime hq)).basepoint) := by
  obtain ⟨e⟩ := fundamentalGroup prime hq
  let h := Lift.gen q (Lift.slope q) .h
  let k := Lift.gen q (Lift.slope q) .k
  have Y := transfer (Lift.filling (Lift.slope_sign prime hq)) e.symm
  refine ⟨e.symm h, e.symm k, Y.generators, ?_, ?_, Y.differences_generate, ?_⟩
  · intro hf
    have hfin := e.toMonoidHom.isOfFinOrder hf
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hfin
    exact (Action.vertex prime hq).1 hfin
  · rw [mem_center_iff]
    intro x
    exact (Y.period x).symm.eq
  · intro G _ φ hc
    exact Y.trivial_of_commute φ (hc (e.symm k))

theorem Vertex.perfect {H : Type} [Group H] (v : Vertex q H) : Monodromy.Perfect H := by
  obtain ⟨h,_,_,_,_,_,ht⟩ := v
  intro A _ φ
  exact ht φ (fun x => mul_comm (φ h) (φ x))

theorem perfect : Monodromy.Perfect (LoopGroup (Space (filling prime hq))
    (cover (filling prime hq)).basepoint) := by
  intro A _ φ x
  let e := MulEquiv.inv' (FundamentalGroup (Space (filling prime hq))
    (cover (filling prime hq)).basepoint)
  have he := (vertex prime hq).perfect (φ.comp e.toMonoidHom) (e.symm x)
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using he

end S4Undecidability.FilledSpace
