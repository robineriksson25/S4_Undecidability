module

public import S4Undecidability.Cyclic
public import S4Undecidability.Triangle
public import S4Undecidability.Source

/-! # Infinite order in the six filling groups, without geometric hypotheses

The projective permutations have finite periods. Their increasing lifts
have powers that are deck shifts. Take the inverse of the product upstairs
for the third lift; this makes the boundary relation exact before the integral
corrections. This proves the group assertions, not the realization by smooth
homology three-spheres.
-/

public section

namespace S4Undecidability.Action

open Projective Unwrap Equiv

private theorem lift_power {f : Perm (X P)} {p : Perm P}
    (inc : StrictMono f) (comm : Commute f (deck P))
    (covers : ∀ x, proj (f x) = p (proj x)) (n : ℕ) (period : p ^ n = 1) :
    ∃ z : ℤ, f ^ n = deck P ^ z := by
  have iter (m : ℕ) (x : X P) : proj ((f ^ m) x) = (p ^ m) (proj x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ' p, Perm.mul_apply, Perm.mul_apply, covers, ih]
  have hinc : StrictMono (⇑(f ^ n)) := by rw [Perm.coe_pow]; exact inc.iterate _
  apply eq_deck_zpow _ hinc (comm.pow_left n)
  intro x; rw [iter, period, Perm.one_apply]

private theorem moves_cut (h : Triangle.K.det = 1) :
    act Triangle.K h ⊥ ≠ ⊥ := by
  intro he
  obtain ⟨c,_,hc⟩ := scale Triangle.K h ⊥
  rw [he, rep_bot] at hc
  have ht := congrFun hc 1
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Triangle.K] at ht

/-- The ordered lift data of §3. Only the subsequent correction needs primality. -/
theorem lifts (q : ℕ) (hq : 7 ≤ q) : Nonempty (Lift.Lifts (X P) q) := by
  obtain ⟨ha,ha₂,B,hb,hb₃,hab⟩ := Triangle.matrices q hq
  obtain ⟨k,ik,ck,pk⟩ := lift_exists _ (Cyclic.good Triangle.K ha)
  obtain ⟨l,il,cl,pl⟩ := lift_exists _ (Cyclic.good B hb)
  obtain ⟨u,hu⟩ := lift_power ik ck pk 2 (Cyclic.period _ ha (.inr ha₂))
  obtain ⟨v,hv⟩ := lift_power il cl pl 3 (Cyclic.period _ hb (.inr hb₃))
  have cover (x : X P) : proj ((k*l) x) = (act Triangle.K ha * act B hb) (proj x) := by
    rw [Perm.mul_apply, pk, pl, Perm.mul_apply]
  have period : (act Triangle.K ha * act B hb) ^ q = 1 := by
    rw [← act_mul]; exact Cyclic.period _ _ hab
  obtain ⟨r,hr⟩ := lift_power (f := k*l) (ik.comp il) (ck.mul_left cl) cover q period
  refine ⟨{ K := k, L := l, H := (k*l)⁻¹, F := deck P
            u := u, v := v, r := -r, s := 0
            increasing := ik, deck := deck_increasing P, moves := deck_moves P
            projects := ?_, kComm := ck, lComm := cl, hComm := (ck.mul_left cl).inv_left
            square := hu, cube := hv, power := ?_, boundary := ?_ }⟩
  · intro n hn
    obtain ⟨x,hx⟩ := proj_surjective P ⊥
    apply moves_cut ha
    rw [← hx, ← pk, hn, proj_deck_zpow]
  · rw [inv_pow, hr, zpow_neg]
  · rw [mul_inv_cancel, zpow_zero]

/-- The group-theoretic part of Lemma 3.1, including infinite order. -/
theorem vertex {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q) :
    let h := Lift.gen q (Lift.slope q) .h
    let k := Lift.gen q (Lift.slope q) .k
    ¬ IsOfFinOrder h ∧ h ^ q ∈ Subgroup.center (Lift.FillingGroup q (Lift.slope q)) ∧
      Subgroup.closure (Set.range (Surgery.difference h k)) = ⊤ := by
  obtain ⟨t⟩ := lifts q hq
  exact t.vertex prime hq

theorem orders : Family.Orders := by
  intro i
  exact (vertex (Six.primes i).1 (Six.primes i).2).1

theorem no_recognizer (src : Source.ThreeNine) :
    ¬ RecognizableOn Family.Perfect Family.Trivial :=
  Source.no_recognizer src orders

end S4Undecidability.Action
