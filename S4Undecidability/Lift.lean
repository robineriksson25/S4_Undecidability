module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import S4Undecidability.Surgery
import Mathlib.Tactic.Ring

/-!
# Adjusting the lifts in Peng, Lemma 3.1

The geometric input is explicit: increasing lifts of the projective action supply
the relations up to deck transformations. The action itself and the construction
of the lifts are not assumed to follow from the abstract group presentation.
-/

public section

namespace S4Undecidability.Lift

open Equiv

/-- Solve the four integral correction equations of §3. The parity of the last
coordinate is inherited from the square of the first lift. -/
theorem corrections (q β u v r s : ℤ) (sign : q + 6 * β = 1 ∨ q + 6 * β = -1)
    (odd : u % 2 = 1) :
    ∃ a b c d : ℤ, u + a * 2 = d ∧ v + b * 3 = -d ∧ r + c * q = d * β ∧
      s + (a + b + c) = 0 ∧ d % 2 = 1 := by
  let J := 3 * u + 2 * v - 6 * s
  let c := (q + 6 * β) * (β * J - r)
  have hc : (q + 6 * β) * c = β * J - r := by
    unfold c
    rcases sign with hs | hs <;> simp [hs]
  let a := u + v - 3 * s - 3 * c
  let b := -s - a - c
  let d := u + a * 2
  refine ⟨a, b, c, d, rfl, ?_, ?_, ?_, ?_⟩
  · unfold d b a
    ring
  · calc
      _ = ((q + 6 * β) * c - (β * J - r)) + d * β := by unfold d a J; ring
      _ = _ := by rw [hc, sub_self, zero_add]
  · unfold b
    ring
  · unfold d
    omega

variable {X : Type*} [LinearOrder X] {q : ℕ} {β : ℤ}

/-- Only K's monotonicity and its nontrivial projection are needed for parity.
The deck shift F acts as x ↦ x + 1 in the intended model. -/
structure Lifts (X : Type*) [LinearOrder X] (q : ℕ) where
  K : Perm X
  L : Perm X
  H : Perm X
  F : Perm X
  u : ℤ
  v : ℤ
  r : ℤ
  s : ℤ
  increasing : StrictMono K
  deck : StrictMono F
  moves : ∃ x, x < F x
  projects : ∀ n : ℤ, K ≠ F ^ n
  kComm : Commute K F
  lComm : Commute L F
  hComm : Commute H F
  square : K ^ 2 = F ^ u
  cube : L ^ 3 = F ^ v
  power : H ^ q = F ^ r
  boundary : K * L * H = F ^ s

private theorem increasing_zpow {F : Perm X} (h : StrictMono F) (a : ℤ) :
    StrictMono (⇑(F ^ a)) := by
  have pos (n : ℕ) : StrictMono (⇑(F ^ n)) := by
    rw [Perm.coe_pow]
    exact h.iterate n
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pos n
  | negSucc n =>
    rw [zpow_negSucc]
    intro x y hxy
    apply (pos (n + 1)).lt_iff_lt.mp
    simpa using hxy

private theorem increasing_involution {P : Perm X} (inc : StrictMono P) (sq : P ^ 2 = 1) :
    P = 1 := by
  apply Equiv.ext
  intro x
  have eq : P (P x) = x := by rw [← Perm.mul_apply, ← pow_two, sq, Perm.one_apply]
  change P x = x
  rcases lt_trichotomy (P x) x with h | h | h
  · exact (h.not_ge (by simpa [eq] using (inc h).le)).elim
  · exact h
  · exact (h.not_ge (by simpa [eq] using (inc h).le)).elim

/-- An even square exponent would make a deck correction of K an increasing
involution. This forces K to be a deck transformation, contradicting its projection. -/
theorem Lifts.odd (t : Lifts X q) : t.u % 2 = 1 := by
  by_contra even
  let n := t.u / 2
  have hu : t.u = n * 2 := by unfold n; omega
  have inc : StrictMono (⇑(t.K * t.F ^ (-n))) :=
    t.increasing.comp (increasing_zpow t.deck (-n))
  have sq : (t.K * t.F ^ (-n)) ^ 2 = 1 := by
    rw [(t.kComm.zpow_right _).mul_pow, t.square, hu, zpow_mul, zpow_neg,
      show (t.F ^ n) ^ (2 : ℤ) = (t.F ^ n) ^ (2 : ℕ) from zpow_natCast _ 2,
      inv_pow, mul_inv_cancel]
  have h := increasing_involution inc sq
  rw [zpow_neg, mul_inv_eq_one] at h
  exact t.projects n h

theorem Lifts.deck_infinite (t : Lifts X q) : ¬IsOfFinOrder t.F := by
  obtain ⟨x, hx⟩ := t.moves
  have step : ∀ n : ℕ, x < (t.F ^ (n + 1)) x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hx.trans (t.deck ih)
  rintro h
  obtain ⟨n, hn, eq⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa [eq] using step m

private theorem infinite_zpow {G : Type*} [Group G] {g : G} (hg : ¬IsOfFinOrder g)
    {n : ℤ} (hn : n ≠ 0) : ¬IsOfFinOrder (g ^ n) := by
  intro h
  obtain ⟨m, hm, eq⟩ := isOfFinOrder_iff_zpow_eq_one.mp h
  exact hg (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n * m, mul_ne_zero hn hm, (zpow_mul ..).trans eq⟩)

/-- The full relations on the images of the four generators. Centrality means
commuting with the generators, not centrality in the whole permutation group. -/
structure Relations {G : Type*} [Group G] (K L H F : G) (q : ℕ) (β : ℤ) : Prop where
  kComm : Commute K F
  lComm : Commute L F
  hComm : Commute H F
  square : K ^ 2 = F
  cube : L ^ 3 = F⁻¹
  power : H ^ q = F ^ β
  boundary : K * L * H = 1

/-- The corrected permutations satisfy all the filling relations; the fiber
and the distinguished element have infinite order. -/
theorem Lifts.corrected (t : Lifts X q) (hq : 7 ≤ q)
    (sign : (q : ℤ) + 6 * β = 1 ∨ (q : ℤ) + 6 * β = -1) :
    ∃ K L H F : Perm X, Relations K L H F q β ∧ ¬IsOfFinOrder F ∧ ¬IsOfFinOrder H := by
  obtain ⟨a,b,c,d,ha,hb,hc,hs,hd⟩ := corrections q β t.u t.v t.r t.s sign t.odd
  have infF := infinite_zpow t.deck_infinite (show d ≠ 0 by omega)
  have powF : (t.H * t.F ^ c) ^ q = (t.F ^ d) ^ β := by
    rw [(t.hComm.zpow_right c).mul_pow, t.power, ← zpow_natCast (t.F ^ c) q,
      ← zpow_mul, ← zpow_add, hc, zpow_mul]
  refine ⟨t.K * t.F ^ a, t.L * t.F ^ b, t.H * t.F ^ c, t.F ^ d, ?_, infF, ?_⟩
  · refine ⟨(t.kComm.zpow_right d).mul_left ((Commute.refl _).zpow_zpow a d),
      (t.lComm.zpow_right d).mul_left ((Commute.refl _).zpow_zpow b d),
      (t.hComm.zpow_right d).mul_left ((Commute.refl _).zpow_zpow c d), ?_, ?_, powF, ?_⟩
    · rw [(t.kComm.zpow_right a).mul_pow, t.square, ← zpow_natCast (t.F ^ a) 2,
        ← zpow_mul, ← zpow_add, ← ha]
      rfl
    · rw [(t.lComm.zpow_right b).mul_pow, t.cube, ← zpow_natCast (t.F ^ b) 3,
        ← zpow_mul, ← zpow_add, ← zpow_neg, ← hb]
      rfl
    · rw [(t.lComm.symm.zpow_left a).mul_mul_mul_comm, ← zpow_add,
        (t.hComm.symm.zpow_left (a+b)).mul_mul_mul_comm, t.boundary,
        ← zpow_add, ← zpow_add, hs, zpow_zero]
  · intro h
    have hp := h.pow (n := q)
    rw [powF] at hp
    exact infinite_zpow infF (show β ≠ 0 by omega) hp

/-- The four letters in the presentation in Lemma 3.1. -/
inductive Letter
  | k | l | h | f

open Letter

/-- Seven relators: three for the central fiber, three for the filling slopes,
and the boundary relation on the pair of pants. -/
@[expose] def relators (q : ℕ) (β : ℤ) : Set (FreeGroup Letter) :=
  let K := FreeGroup.of k
  let L := FreeGroup.of l
  let H := FreeGroup.of h
  let F := FreeGroup.of f
  {K * F * (F * K)⁻¹, L * F * (F * L)⁻¹, H * F * (F * H)⁻¹,
    K ^ 2 * F⁻¹, L ^ 3 * (F⁻¹)⁻¹, H ^ q * (F ^ β)⁻¹, K * L * H}

abbrev FillingGroup (q : ℕ) (β : ℤ) := PresentedGroup (relators q β)

abbrev gen (q : ℕ) (β : ℤ) (x : Letter) : FillingGroup q β := PresentedGroup.of x

private theorem satisfies_iff {G : Type*} [Group G] (φ : FreeGroup Letter →* G) :
    (∀ w ∈ relators q β, φ w = 1) ↔
      Relations (φ (.of k)) (φ (.of l)) (φ (.of h)) (φ (.of f)) q β := by
  simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff, or_imp, forall_and,
    forall_eq, map_mul, map_inv, map_pow, map_zpow, mul_inv_eq_one]
  exact ⟨fun ⟨a,b,c,d,e,j,g⟩ => ⟨a,b,c,d,e,j,g⟩,
    fun p => ⟨p.kComm, p.lComm, p.hComm, p.square, p.cube, p.power, p.boundary⟩⟩

/-- In the actual presentation, no extra generation or centrality hypotheses
are needed to apply the differences theorem from §3. -/
theorem filling (sign : (q : ℤ) + 6 * β = 1 ∨ (q : ℤ) + 6 * β = -1) :
    Surgery.Filling (gen q β h) (gen q β k) (gen q β l) (gen q β f) q β := by
  have rel : Relations (gen q β k) (gen q β l) (gen q β h) (gen q β f) q β :=
    (satisfies_iff (PresentedGroup.mk (relators q β))).mp
      (fun _ hw => PresentedGroup.one_of_mem hw)
  refine ⟨?_, ?_, rel.square, rel.cube, rel.power, rel.boundary, sign⟩
  · let D := Subgroup.closure ({gen q β h, gen q β k} : Set (FillingGroup q β))
    have hk : gen q β k ∈ D := Subgroup.subset_closure (by simp)
    have hh : gen q β h ∈ D := Subgroup.subset_closure (by simp)
    apply top_unique
    intro g _
    refine PresentedGroup.generated_by _ D ?_ g
    intro x
    change gen q β x ∈ D
    cases x with
    | k => exact hk
    | h => exact hh
    | f => rw [← rel.square]; exact D.pow_mem hk 2
    | l =>
      have eq := (mul_eq_one_iff_eq_inv.mp rel.boundary).symm
      rw [← inv_mul_eq_iff_eq_mul] at eq
      rw [← eq]
      exact D.mul_mem (D.inv_mem hk) (D.inv_mem hh)
  · intro x
    apply Commute.symm
    rw [← Subgroup.mem_centralizer_singleton_iff]
    apply PresentedGroup.generated_by _ _ _ x
    intro y
    rw [Subgroup.mem_centralizer_singleton_iff]
    cases y with
    | k => exact rel.kComm
    | l => exact rel.lComm
    | h => exact rel.hComm
    | f => exact Commute.refl _

/-- The representation into permutations detects the infinite orders of f and h
in the presented group itself. This is conditional only on the stated lift data
and the arithmetic restrictions on q and β. -/
theorem Lifts.infinite_order (t : Lifts X q) (hq : 7 ≤ q)
    (sign : (q : ℤ) + 6 * β = 1 ∨ (q : ℤ) + 6 * β = -1) :
    ¬IsOfFinOrder (gen q β f) ∧ ¬IsOfFinOrder (gen q β h) := by
  obtain ⟨K,L,H,F,rel,infF,infH⟩ := t.corrected hq sign
  let ρ : Letter → Perm X
    | k => K
    | l => L
    | h => H
    | f => F
  have ok : ∀ w ∈ relators q β, FreeGroup.lift ρ w = 1 := by
    apply (satisfies_iff _).mpr
    simpa only [FreeGroup.lift_apply_of] using
      (show Relations (ρ k) (ρ l) (ρ h) (ρ f) q β from rel)
  have transfer (i : Letter) (hi : ¬IsOfFinOrder (ρ i)) : ¬IsOfFinOrder (gen q β i) := by
    intro fin
    have him := (PresentedGroup.toGroup ok).isOfFinOrder fin
    rw [gen, PresentedGroup.toGroup.of] at him
    exact hi him
  exact ⟨transfer f infF, transfer h infH⟩

/-- The paper's β = (ε - q)/6, with the sign selected by the residue of q. -/
@[expose] def slope (q : ℕ) : ℤ := -(((q : ℤ) + 1) / 6)

theorem slope_sign (prime : q.Prime) (hq : 7 ≤ q) :
    (q : ℤ) + 6 * slope q = 1 ∨ (q : ℤ) + 6 * slope q = -1 := by
  have h₂ := prime.eq_two_or_odd
  have h₃ : ¬ 3 ∣ q := by rw [prime.dvd_iff_eq (by decide)]; omega
  unfold slope
  omega

/-- The algebraic conclusions of Lemma 3.1, with the geometric lift data explicit.
For the separation argument only the central power and differences are needed;
the infinite order is used separately in the embedding argument. -/
theorem Lifts.vertex (t : Lifts X q) (prime : q.Prime) (hq : 7 ≤ q) :
    let h₀ := gen q (slope q) h
    let k₀ := gen q (slope q) k
    ¬IsOfFinOrder h₀ ∧ h₀ ^ q ∈ Subgroup.center (FillingGroup q (slope q)) ∧
      Subgroup.closure (Set.range (Surgery.difference h₀ k₀)) = ⊤ := by
  have hs := slope_sign prime hq
  have Y := filling hs
  exact ⟨(t.infinite_order hq hs).2, Subgroup.mem_center_iff.mpr
    (fun x => (Y.period x).symm.eq), Y.differences_generate⟩

end S4Undecidability.Lift
