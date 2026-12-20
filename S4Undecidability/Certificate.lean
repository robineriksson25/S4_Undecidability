module

public import S4Undecidability.Action
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Effective certificate search and recognition (Peng §§2, 8)

The certificate verifier and geometric facts are parameters; the following
reduction proves neither their existence nor the classification theorem.
The search only needs to terminate on outputs of the six-factor construction.
-/

@[expose] public section

namespace S4Undecidability.Certificate

open WordMap Presentation Family

/-- The topological target used by the smooth recognition interface. -/
abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

def SurgeryCode (c : Family.Code) : Prop :=
  ∃ R V, decode c = Six.rels R V

/-- A natural number encodes the candidate output together with its evidence.
The T parameter interprets output codes as spaces. We need a basepoint only
on certified outputs; invalid inputs need not even be nonempty. -/
structure Search {Y : Type} [Primcodable Y] (T : Y → Type) [∀ y, TopologicalSpace (T y)]
    (promise : Y → Prop) where
  check : Family.Code → ℕ → Prop
  verify : ComputablePred (fun p : Family.Code × ℕ => check p.1 p.2)
  extract : ℕ → Y
  compute : Computable extract
  complete : ∀ c, SurgeryCode c → ∃ n, check c n
  sound : ∀ c n, SurgeryCode c → check c n →
    promise (extract n) ∧ PathConnectedSpace (T (extract n)) ∧
      ∃ x : T (extract n), Nonempty (FundamentalGroup (T (extract n)) x ≃*
        PresentedGroup (decode c))

variable {Y : Type} [Primcodable Y] {T : Y → Type} [∀ y, TopologicalSpace (T y)]
  {promise : Y → Prop}

/-- Precompose the verifier with the presentation algorithm *before* applying
unbounded search. No decision procedure for SurgeryCode is used. -/
theorem Search.run (s : Search T promise) {I : Type} [Primcodable I]
    {gen : I → Family.Code} (hg : Computable gen) (ok : ∀ w, SurgeryCode (gen w)) :
    ∃ f : I → Y, Computable f ∧ ∀ w,
      promise (f w) ∧ PathConnectedSpace (T (f w)) ∧
      ∃ x : T (f w), Nonempty (FundamentalGroup (T (f w)) x ≃* PresentedGroup (decode (gen w))) := by
  classical
  have ex (w : I) := s.complete (gen w) (ok w)
  have computable : ComputablePred (fun p : I × ℕ => s.check (gen p.1) p.2) := by
    apply ComputablePred.computable_of_manyOneReducible _ s.verify
    exact ⟨fun p => (gen p.1, p.2), (hg.comp Computable.fst).pair Computable.snd, fun _ => Iff.rfl⟩
  exact ⟨_, s.compute.comp (Computable.find (P := fun w n => s.check (gen w) n) computable ex),
    fun w => s.sound _ _ (ok w) (Nat.find_spec (ex w))⟩

/-- Recover simple connectivity from the fundamental group at the one
basepoint supplied in a certificate. -/
theorem simply_connected {A : Type} [TopologicalSpace A] [PathConnectedSpace A]
    (x : A) (h : Subsingleton (FundamentalGroup A x)) : SimplyConnectedSpace A := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  intro y γ
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  have he := e.injective (h.elim (e (FundamentalGroup.fromPath ⟦γ⟧)) (e 1))
  exact Quotient.exact (show (⟦γ⟧ : Path.Homotopic.Quotient y y) = ⟦Path.refl y⟧ from
    congrArg FundamentalGroup.toPath he)

/-- Conditional recognition reduction. Applying classification to the empty
word already forces S to be simply connected. The classification input is
needed only on the promised class, not on arbitrary topological spaces. -/
theorem alternative (src : Source.ThreeNine) (s : Search T promise)
    (S : Type) [TopologicalSpace S]
    (classify : ∀ y, promise y → SimplyConnectedSpace (T y) → Nonempty (T y ≃ₜ S)) :
    ∃ (p : Source.Slots) (k : Set (FreeGroup PathSystem.Vertex)) (f : Words (Fin 3) → Y),
      ¬ ComputablePred (wordProblem (Source.relations p)) ∧
      k.Finite ∧ ¬ ComputablePred (wordProblem k) ∧ Computable f ∧
      ∀ w, promise (f w) ∧
        (wordProblem (Source.relations p) w ↔ Nonempty (T (f w) ≃ₜ S)) ∧
        (¬ wordProblem (Source.relations p) w →
          ∃ x : T (f w), ∃ j : PresentedGroup k →* FundamentalGroup (T (f w)) x,
            Function.Injective j) := by
  obtain ⟨p,hp⟩ := src
  let _ : Finite ↥(Source.relations p) := (Set.finite_range _).to_subtype
  let tab := Placement.ofCard (Source.bound p)
  let n : Option (Fin 3) ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  obtain ⟨g,hg,h⟩ := Family.algorithm tab n Action.orders
  obtain ⟨f,hf,cert⟩ := s.run hg (fun w => ⟨_,_,(h w).1⟩)
  have criterion (w) : wordProblem (Source.relations p) w ↔ SimplyConnectedSpace (T (f w)) := by
    obtain ⟨_,pc,x,⟨e⟩⟩ := cert w
    rw [(h w).2, Trivial]
    constructor
    · intro ht
      apply simply_connected x
      exact ⟨fun a b => e.injective (ht.elim _ _)⟩
    · intro sc
      exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  have empty : wordProblem (Source.relations p) [] := by
    rw [wordProblem, ← FreeGroup.one_eq_mk, map_one]
  obtain ⟨unit⟩ := classify _ (cert []).1 ((criterion []).mp empty)
  have target := unit.toHomotopyEquiv.simplyConnectedSpace_iff.mp ((criterion []).mp empty)
  refine ⟨p, Reduction.pathRels tab n, f, hp, Source.path_finite _ _,
    Reduction.path_unsolvable tab n hp, hf, fun w => ⟨(cert w).1, ?_, ?_⟩⟩
  · rw [criterion]
    exact ⟨classify _ (cert w).1, fun ⟨homeo⟩ => homeo.toHomotopyEquiv.simplyConnectedSpace⟩
  · intro hn
    obtain ⟨_,_,x,⟨e⟩⟩ := cert w
    rw [(h w).1] at e
    have hj := Family.embeds tab n Action.orders (FreeGroup.mk w) hn
    exact ⟨x, e.symm.toMonoidHom.comp (Six.fromPath _ _), e.symm.injective.comp hj⟩

/-- The procedure need only halt on the promised class. -/
theorem no_recognizer (src : Source.ThreeNine) (s : Search T promise)
    (S : Type) [TopologicalSpace S]
    (classify : ∀ y, promise y → SimplyConnectedSpace (T y) → Nonempty (T y ≃ₜ S)) :
    ¬ RecognizableOn promise (fun y => Nonempty (T y ≃ₜ S)) := by
  obtain ⟨_,_,_,hp,_,_,hf,h⟩ := alternative src s S classify
  exact fun recg => hp (recg.pullback hf (fun w => (h w).1) (fun w => (h w).2.1))

end S4Undecidability.Certificate
