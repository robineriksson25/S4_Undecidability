module

public import S4Undecidability.Orbit
public import S4Undecidability.Model
public import S4Undecidability.Three
public import S4Undecidability.Exponents
public import S4Undecidability.WordMap

/-!
# From a word problem to the five-vertex path (Peng, §§5–8)

No assumptions on the model or on the affine orbit remain. The presentation
of the source group is a parameter; unsolvability is only needed for the last
transfer, not for correctness of the transformation.
-/

@[expose] public section

namespace S4Undecidability.Reduction

open Slices Factors WordMap

section Comparison

variable (W : FreeGroup Primary)

/-- The comparison homomorphism need not be faithful on the full group B. -/
def realize : Three.B W →* Model.M W :=
  Three.lift W (Model.b W) (Model.s W) (Model.relations W) (Model.relator W)

theorem realize_subst (i : Slice) (x : L) :
    realize W (Three.subst W i x) = Model.embed W (Intersection.slice (Z W) i x) := by
  obtain ⟨w,rfl⟩ := project_surjective x
  rw [realize, Three.lift_subst_project, Model.eval]

/-- Lemma 7.2: the substitutions are faithful and intersect exactly in Z. -/
theorem faithful (i : Slice) : Function.Injective (Three.subst W i) :=
  Intersection.substitution_injective (Z W) (Three.subst W) (realize W)
    (Model.embed W) (Model.embed_injective W) (realize_subst W) i

theorem exact_intersection {i j : Slice} (h : i ≠ j) (x y : L) :
    Three.subst W i x = Three.subst W j y ↔ x = y ∧ x ∈ Z W :=
  Intersection.substitution_eq_iff (Z W) (Three.subst W) (realize W)
    (Model.embed W) (Model.embed_injective W) (realize_subst W) (Three.agree W) h x y

theorem compare_word (u : FreeGroup Primary) :
    PresentedGroup.mk (Three.rels W) (Three.U u) = 1 ↔ project u ∈ Z W := by
  rw [Three.mk_U, mul_inv_eq_one, exact_intersection W (by decide : (0 : Slice) ≠ 1),
    and_iff_right rfl]

end Comparison

variable {X : Type} {rels : Set (FreeGroup X)} (t : Placement.Table rels) (num : Option X ↪ ℕ)

/-- The literal word from Proposition 5.1, as an element of the free group. -/
def U (w : FreeGroup X) := Three.U (Orbit.test num w)

abbrev pathRels := Path.pathRels (Path.pathWords 160205) (Three.R (Orbit.W t num))

def V (w : FreeGroup X) : FreeGroup (Path.Vertex Bool) :=
  bracket (FreeGroup.of .mid) (Path.incl (U num w))

theorem U_correct (w : FreeGroup X) :
    PresentedGroup.mk (Three.rels (Orbit.W t num)) (U num w) = 1 ↔
      PresentedGroup.mk rels w = 1 := by
  rw [U, compare_word, Orbit.membership]

/-- The computable word of §8 either vanishes or has infinite order; the
finite nontrivial case is excluded, not merely left unclassified. -/
theorem path_cases (w : FreeGroup X) :
    (PresentedGroup.mk rels w = 1 ↔ PresentedGroup.mk (pathRels t num) (V num w) = 1) ∧
    (PresentedGroup.mk rels w ≠ 1 →
      ¬ IsOfFinOrder (PresentedGroup.mk (pathRels t num) (V num w))) := by
  have h := Path.lemma_5_2 160205 (Three.R (Orbit.W t num)) (U num w)
  rw [V, map_bracket]
  exact ⟨(U_correct t num w).symm.trans h.1, fun hn => h.2 (mt (U_correct t num w).mp hn)⟩

/-- A fixed coding of the five path vertices by two copies of Bool and a point. -/
def vertexEquiv : Option (Bool ⊕ Bool) ≃ Path.Vertex Bool where
  toFun
    | none => .mid
    | some (.inl i) => .orig i
    | some (.inr i) => .copy i
  invFun
    | .mid => none
    | .orig i => some (.inl i)
    | .copy i => some (.inr i)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by intro i; cases i <;> rfl

instance vertexCoding : Primcodable (Path.Vertex Bool) :=
  Primcodable.ofEquiv (Option (Bool ⊕ Bool)) vertexEquiv.symm

variable [Primcodable X] [Finite X]

/-- Compose fixed substitutions first, so no computability instance for
the intermediate alphabet of size 32041 is needed. -/
theorem U_realizable : Realizable (U num) := by
  let c := Orbit.block num (0 : Primary) 179
  let f (i : Slice) := (Affine.eval (FreeGroup.of false) (FreeGroup.of true) i).comp c
  have hb : Realizable (fun w : FreeGroup X =>
      bracket (FreeGroup.map some w) (FreeGroup.of none)) :=
    (Realizable.hom (FreeGroup.map some)).bracket (Realizable.const _)
  exact ((Realizable.hom (f 0)).comp hb).mul ((Realizable.hom (f 1)).comp hb).inv

theorem V_realizable : Realizable (V num) :=
  (Realizable.const (FreeGroup.of Path.Vertex.mid)).bracket
    ((Realizable.hom Path.incl).comp (U_realizable num))

theorem reduce_to_three : wordProblem rels ≤₀ wordProblem (Three.rels (Orbit.W t num)) :=
  (U_realizable num).wordProblem_reduction fun w => (U_correct t num w).symm

theorem reduce_to_path : wordProblem rels ≤₀ wordProblem (pathRels t num) :=
  (V_realizable num).wordProblem_reduction fun w => (path_cases t num w).1

theorem path_unsolvable (hp : ¬ ComputablePred (wordProblem rels)) :
    ¬ ComputablePred (wordProblem (pathRels t num)) :=
  (V_realizable num).unsolvable (fun w => (path_cases t num w).1) hp

/-- The algebraic reduction for a small finite presentation. The fixed relator R
is independent of the input word. The cardinal bound supplies the table and
the stronger version of Lemma 6.1 allows any injective numbering. No algorithm
to find a triviality witness (or a uniform choice of presentations) is used. -/
theorem small_presentation [Finite ↥rels] (bound : Nat.card X + Nat.card ↥rels ≤ 21) :
    ∃ (R : FreeGroup Bool) (u : FreeGroup X → FreeGroup Bool)
      (v : FreeGroup X → FreeGroup (Path.Vertex Bool)),
      R ∈ commutator (FreeGroup Bool) ∧ Realizable u ∧ Realizable v ∧
      (∀ w, PresentedGroup.mk (Path.baseRels (Path.pathWords 160205) R) (u w) = 1 ↔
        PresentedGroup.mk rels w = 1) ∧
      (∀ w, (PresentedGroup.mk rels w = 1 ↔
        PresentedGroup.mk (Path.pathRels (Path.pathWords 160205) R) (v w) = 1) ∧
        (PresentedGroup.mk rels w ≠ 1 → ¬ IsOfFinOrder
          (PresentedGroup.mk (Path.pathRels (Path.pathWords 160205) R) (v w)))) ∧
      wordProblem rels ≤₀ wordProblem (Path.baseRels (Path.pathWords 160205) R) ∧
      wordProblem rels ≤₀ wordProblem (Path.pathRels (Path.pathWords 160205) R) := by
  let tab := Placement.ofCard bound
  let n : Option X ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  exact ⟨Three.R (Orbit.W tab n), U n, V n, Three.R_mem_commutator _,
    U_realizable n, V_realizable n, U_correct tab n, path_cases tab n,
    reduce_to_three tab n, reduce_to_path tab n⟩

end S4Undecidability.Reduction
