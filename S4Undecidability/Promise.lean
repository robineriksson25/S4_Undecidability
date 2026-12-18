module

public import S4Undecidability.Family

/-! # Perfectness and the promise in the reduction

No uniformity in the choice of the fixed small presentation is assumed.
An algorithm on a promise may diverge outside the promised class.
-/

@[expose] public section

namespace S4Undecidability

/-- Every abelian image of every surgery presentation is trivial.
This argument does not assume the word is trivial or any infinite-order data. -/
theorem Six.abelian_image (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)
    {A : Type*} [CommGroup A] (φ : Six.G R V →* A) (x : Six.G R V) : φ x = 1 := by
  change x ∈ φ.ker
  apply PresentedGroup.generated_by
  rintro ⟨i,a⟩
  have Y := Lift.filling (Lift.slope_sign (Six.primes i).1 (Six.primes i).2)
  have h := Y.trivial_of_commute (φ.comp (Six.factor R V i))
    (mul_comm _ _) (Lift.gen (Six.q i) (Lift.slope (Six.q i)) a)
  rw [MonoidHom.comp_apply, Six.factor_on] at h
  exact h

theorem Six.perfect (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex) :
    commutator (Six.G R V) = ⊤ := by
  rw [← Group.Abelianization.ker_of]
  exact top_unique fun x _ => Six.abelian_image R V Group.Abelianization.of x

/-- The partial procedure must return the correct Boolean on each promised input.
It need not detect whether its input is promised. -/
def RecognizableOn {Y : Type} [Primcodable Y] (promise answer : Y → Prop) : Prop :=
  ∃ p : Y → Part Bool, Partrec p ∧ ∀ y, promise y →
    ∃ b, b ∈ p y ∧ (b = true ↔ answer y)

/-- Total computable output inside a promise suffices; no decision procedure for
the promise or behavior of the recognizer off the promise is required. -/
theorem RecognizableOn.pullback {X Y : Type} [Primcodable X] [Primcodable Y]
    {promise answer : Y → Prop} (h : RecognizableOn promise answer)
    {f : X → Y} (hf : Computable f) (ok : ∀ w, promise (f w))
    {P : X → Prop} (correct : ∀ w, P w ↔ answer (f w)) : ComputablePred P := by
  classical
  obtain ⟨p,hp,spec⟩ := h
  refine ⟨inferInstance, (hp.comp hf).of_eq_tot ?_⟩
  intro w
  obtain ⟨b,hb,he⟩ := spec _ (ok w)
  have eq : decide (P w) = b := by
    cases b with
    | false => exact decide_eq_false_iff_not.mpr fun hP =>
        Bool.false_ne_true (he.mpr ((correct w).mp hP))
    | true => exact decide_eq_true ((correct w).mpr (he.mp rfl))
  rw [eq]
  exact hb

namespace Family

open WordMap Presentation

abbrev Code := List (Words Six.Alphabet)

def Perfect (l : Code) : Prop :=
  commutator (PresentedGroup (decode l)) = ⊤

variable {X : Type} [Primcodable X] {d : Set (FreeGroup X)}

/-- Transfer to any promise containing all presentations in the constructed
family, with freedom to change the output type (e.g. to triangulation codes). -/
theorem transfer {Y : Type} [Primcodable Y] (tab : Placement.Table d)
    (num : Option X ↪ ℕ) (inf : Orders) (hu : ¬ ComputablePred (wordProblem d))
    (promise answer : Y → Prop) {f : Words X → Y} (hf : Computable f)
    (inside : ∀ w, promise (f w))
    (correct : ∀ w, Subsingleton (GroupAt tab num (FreeGroup.mk w)) ↔ answer (f w)) :
    ¬ RecognizableOn promise answer :=
  fun h => hu (h.pullback hf inside (fun w =>
    (trivial_iff tab num inf (FreeGroup.mk w)).symm.trans (correct w)))

/-- Conditional undecidability even with the promise that the group is perfect.
The two external inputs are stated explicitly. -/
theorem perfect_promise [Finite X] [Finite ↥d] (bound : Nat.card X + Nat.card ↥d ≤ 21)
    (inf : Orders) (hu : ¬ ComputablePred (wordProblem d)) :
    ¬ RecognizableOn Perfect Trivial := by
  let n : Option X ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  obtain ⟨f,hf,he⟩ := algorithm (Placement.ofCard bound) n inf
  intro h
  apply hu
  refine h.pullback hf ?_ (fun w => (he w).2)
  intro w
  rw [Perfect, (he w).1]
  exact Six.perfect _ _

end Family

end S4Undecidability
