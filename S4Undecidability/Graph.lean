module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import S4Undecidability.Basic
import Mathlib.Tactic.Group

/-!
# Isolating the commutators in Peng, Lemma 4.2

The groups `H i` below are their **images** in the surgery group, not assumed
embedded. We only use the positive-index groups. The data on the zeroth
factor enters via its element `t` and one relation in `separate`.
-/

@[expose] public section

namespace S4Undecidability.Graph

open Subgroup

variable {ι G : Type*} [Group G]

/-- Positive-index factors, the generating condition (3.1), and the
positive-index centralizer relations in (4.3). -/
structure System (ι G : Type*) [Group G] where
  H : ι → Subgroup G
  h : ι → G
  k : ι → G
  t : G
  q : ι → ℕ
  h_mem : ∀ i, h i ∈ H i
  k_mem : ∀ i, k i ∈ H i
  nonzero : ∀ i, q i ≠ 0
  coprime : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j)
  periodic : ∀ i, h i ^ q i ∈ centralizer (H i)
  generators : ∀ i, H i ≤ closure (Set.range fun a : ℤ =>
    (h i ^ a)⁻¹ * k i * h i ^ a * (k i)⁻¹)
  surgery : ∀ i, t * (h i)⁻¹ ∈ centralizer (H i)

namespace System

variable (D : System ι G)

/-- The distinguished generators, and hence their words, are fixed by `t`. -/
theorem fixes_words {x : G} (hx : x ∈ closure (Set.range D.h)) : Commute D.t x := by
  suffices D.t ∈ centralizer (closure (Set.range D.h)) from
    (show Commute x D.t from this x hx).symm
  rw [centralizer_closure]
  rintro _ ⟨i, rfl⟩
  have hs : Commute (D.h i) (D.t * (D.h i)⁻¹) := D.surgery i _ (D.h_mem i)
  simpa using (hs.mul_right (Commute.refl (D.h i))).eq

/-- A power of `t` can be replaced by a congruent power of `h i` when acting on `H i`. -/
theorem conjugate (i : ι) {x : G} (hx : x ∈ D.H i) {m a : ℤ}
    (ha : m ≡ a [ZMOD D.q i]) :
    (MulAut.conj (D.t ^ m)).symm x = (D.h i ^ a)⁻¹ * x * D.h i ^ a := by
  have hs : Commute (D.t * (D.h i)⁻¹) (D.h i) :=
    (show Commute (D.h i) _ from D.surgery i _ (D.h_mem i)).symm
  have h₁ : Commute (D.t * (D.h i)⁻¹) x :=
    (show Commute x _ from D.surgery i x hx).symm
  have h₂ : Commute (D.h i ^ D.q i) x :=
    (show Commute x _ from D.periodic i x hx).symm
  obtain ⟨b, hb⟩ := Int.modEq_iff_add_fac.mp ha.symm
  have he : D.t ^ m = ((D.t * (D.h i)⁻¹) ^ m * (D.h i ^ D.q i) ^ b) * D.h i ^ a := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_add, add_comm, ← hb,
      ← hs.mul_zpow, inv_mul_cancel_right]
  rw [MulAut.conj_symm_apply, he, mul_inv_rev, ← mul_assoc _ _ (D.h i ^ a),
    mul_assoc _ _ x, mul_assoc (D.h i ^ a)⁻¹,
    ((h₁.zpow_left m).mul_left (h₂.zpow_left b)).inv_mul_cancel]

/-- The aspects of a conjugation needed for the unchanged portions of a word. -/
structure LocalAt (i : ι) (φ : MulAut G) : Prop where
  off : ∀ j, j ≠ i → ∀ x ∈ D.H j, φ x = x
  fixed : ∀ x, Commute D.t x → φ x = x

variable [Fintype ι]

/-- The Chinese remainder operation in §4.2, for any integer exponent. -/
theorem isolate (i : ι) (a : ℤ) :
    ∃ φ : MulAut G, D.LocalAt i φ ∧
      ∀ x ∈ D.H i, φ x = (D.h i ^ a)⁻¹ * x * D.h i ^ a := by
  classical
  let r (j : ι) : ℤ := if j = i then a else 0
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset
    (fun j => (r j % D.q j).toNat) D.q Finset.univ (fun j _ => D.nonzero j)
    (fun j _ l _ hjl => D.coprime j l hjl)
  have congr (j : ι) : (m : ℤ) ≡ r j [ZMOD D.q j] := by
    have hj := Int.natCast_modEq_iff.mpr (hm j (Finset.mem_univ _))
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (D.nonzero j)))] at hj
    exact hj.trans (Int.mod_modEq _ _)
  refine ⟨(MulAut.conj (D.t ^ (m : ℤ))).symm, ⟨?_, ?_⟩, ?_⟩
  · intro j hji x hx
    rw [D.conjugate j hx (congr j)]
    simp [r, hji]
  · intro x hx
    exact (hx.zpow_left m).inv_mul_cancel
  · intro x hx
    exact D.conjugate i hx (by simpa [r] using congr i)

/-- Equality of two commutators detects an element of the centralizer. -/
theorem difference {x y L : G} (e : bracket x L = bracket y L) : Commute (x * y⁻¹) L := by
  unfold bracket at e
  symm
  show L * (x * y⁻¹) = x * y⁻¹ * L
  calc
    _ = L * x * (y⁻¹ * L⁻¹ * y * L) * L⁻¹ * y⁻¹ * L := by group
    _ = x * y⁻¹ * L := by rw [← e]; group

/-- First separation: cancel the unchanged suffix, then use (3.1). -/
theorem first (i : ι) {L W : G}
    (hL : ∀ φ, D.LocalAt i φ → φ L = L) (hW : ∀ φ, D.LocalAt i φ → φ W = W)
    (hP : Commute D.t (bracket (D.k i) L * W)) : L ∈ centralizer (D.H i) := by
  have h : D.H i ≤ centralizer {L} := by
    refine (D.generators i).trans ((closure_le _).mpr ?_)
    rintro _ ⟨a, rfl⟩
    obtain ⟨φ, hφ, on_i⟩ := D.isolate i a
    have eq := hφ.fixed _ hP
    rw [map_mul, hW φ hφ, mul_right_cancel_iff] at eq
    apply mem_centralizer_singleton_iff.mpr
    apply difference
    simpa only [bracket, map_mul, map_inv, hL φ hφ, on_i _ (D.k_mem i)] using eq
  exact fun x hx => (mem_centralizer_singleton_iff.mp (h hx)).eq

/-- Second separation: a later neighbor can be removed from the left of a word
centralizing `H i`, and its whole group centralizes `H i`. -/
theorem second {i j : ι} (hij : i ≠ j) {W : G}
    (hW : ∀ φ, D.LocalAt j φ → φ W = W)
    (hc : D.k j * W ∈ centralizer (D.H i)) :
    D.H j ≤ centralizer (D.H i) ∧ W ∈ centralizer (D.H i) := by
  let C := centralizer (D.H i : Set G)
  have hj : D.H j ≤ C := by
    refine (D.generators j).trans ((closure_le _).mpr ?_)
    rintro _ ⟨a, rfl⟩
    obtain ⟨φ, hφ, on_j⟩ := D.isolate j a
    have moved : φ (D.k j * W) ∈ C := by
      intro x hx
      simpa only [map_mul, hφ.off i hij x hx] using congrArg φ (hc x hx)
    have h := C.mul_mem moved (C.inv_mem hc)
    rw [map_mul, on_j _ (D.k_mem j), hW φ hφ, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right] at h
    exact h
  exact ⟨hj, by simpa using C.mul_mem (C.inv_mem (hj (D.k_mem j))) hc⟩

/-- The word obtained by prepending the listed neighbor letters to `R`. -/
def word (l : List ι) (R : G) := (l.map D.k).prod * R

/-- The ordered product `P` of (4.2), restricted to a list of vertices. -/
def product (later : ι → List ι) (R : ι → G) (vertices : List ι) : G :=
  (vertices.map fun i => bracket (D.k i) (D.word (later i) (R i))).prod

omit [Fintype ι] in
theorem word_fixed {i : ι} {φ : MulAut G} (hφ : D.LocalAt i φ)
    {l : List ι} (hi : i ∉ l) {R : G} (hR : Commute D.t R) :
    φ (D.word l R) = D.word l R := by
  unfold word
  rw [map_mul, hφ.fixed _ hR, ← List.prod_map_hom]
  congr 2
  exact List.map_congr_left fun j hj =>
    hφ.off j (by rintro rfl; contradiction) _ (D.k_mem j)

/-- Iterate the second separation until only `R` remains. -/
theorem strip (i : ι) (l : List ι) (hn : l.Nodup) (hi : i ∉ l)
    {R : G} (hR : Commute D.t R) (hc : D.word l R ∈ centralizer (D.H i)) :
    R ∈ centralizer (D.H i) ∧ ∀ j ∈ l, D.H j ≤ centralizer (D.H i) := by
  induction l with
  | nil => simpa [word] using hc
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    rw [List.mem_cons, not_or] at hi
    have hcons : D.k j * D.word l R ∈ centralizer (D.H i) := by
      simpa only [word, List.map_cons, List.prod_cons, mul_assoc] using hc
    obtain ⟨hji, htail⟩ := D.second hi.1 (fun _ hφ => D.word_fixed hφ hj hR) hcons
    obtain ⟨hres, hall⟩ := ih hl hi.2 htail
    exact ⟨hres, List.forall_mem_cons.mpr ⟨hji, hall⟩⟩

variable [LinearOrder ι] {later : ι → List ι} {R : ι → G}

omit [Fintype ι] in
theorem suffix_fixed {i : ι} {φ : MulAut G} (hφ : D.LocalAt i φ)
    (orientation : ∀ j, ∀ k ∈ later j, j < k)
    (hR : ∀ j, Commute D.t (R j))
    {l : List ι} (hl : ∀ j ∈ l, i < j) :
    φ (D.product later R l) = D.product later R l := by
  unfold product
  rw [← List.prod_map_hom]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  have hji : i ∉ later j := fun hij => (hl j hj).not_gt (orientation _ _ hij)
  simp only [Function.comp_apply, bracket, map_mul, map_inv, D.word_fixed hφ hji (hR j),
    hφ.off j (hl j hj).ne' _ (D.k_mem j)]

/-- The two separations, by induction on the ordered product and on each
neighbor list. `R` may involve any of the distinguished generators. -/
theorem separate_product (orientation : ∀ i, ∀ j ∈ later i, i < j)
    (simple : ∀ i, (later i).Nodup) (hR : ∀ i, Commute D.t (R i))
    (l : List ι) (order : l.Pairwise (· < ·))
    (hP : Commute D.t (D.product later R l)) :
    D.product later R l = 1 ∧ ∀ i ∈ l,
      R i ∈ centralizer (D.H i) ∧ ∀ j ∈ later i, D.H j ≤ centralizer (D.H i) := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    obtain ⟨hl, horder⟩ := List.pairwise_cons.mp order
    have hi : i ∉ later i := fun hi => lt_irrefl i (orientation i i hi)
    have hhead : D.product later R (i :: l) =
        bracket (D.k i) (D.word (later i) (R i)) * D.product later R l := rfl
    rw [hhead] at hP ⊢
    have hw := D.first i (fun _ hφ => D.word_fixed hφ hi (hR i))
      (fun _ hφ => D.suffix_fixed hφ orientation hR hl) hP
    have comm : Commute (D.k i) (D.word (later i) (R i)) := hw _ (D.k_mem i)
    have he : bracket (D.k i) (D.word (later i) (R i)) = 1 := by
      rw [bracket, mul_assoc _ _ (D.k i), mul_assoc, comm.symm.inv_mul_cancel, inv_mul_cancel]
    rw [he, one_mul] at hP ⊢
    obtain ⟨hone, htail⟩ := ih horder hP
    exact ⟨hone, List.forall_mem_cons.mpr ⟨D.strip i _ (simple i) hi (hR i) hw, htail⟩⟩

/-- Peng, Lemma 4.2. The one additional relation used from the zeroth factor
is that `t` commutes with `B₀ = V P t⁻¹`. No injectivity assumptions are needed. -/
theorem separate (orientation : ∀ i, ∀ j ∈ later i, i < j)
    (simple : ∀ i, (later i).Nodup)
    (hR : ∀ i, R i ∈ closure (Set.range D.h))
    {V : G} (hV : V ∈ closure (Set.range D.h))
    (l : List ι) (order : l.Pairwise (· < ·)) (covers : ∀ i, i ∈ l)
    (h₀ : Commute D.t (V * D.product later R l * D.t⁻¹)) :
    D.product later R l = 1 ∧ ∀ i,
      R i ∈ centralizer (D.H i) ∧ ∀ j ∈ later i, D.H j ≤ centralizer (D.H i) := by
  have hP : Commute D.t (D.product later R l) := by
    simpa using (D.fixes_words hV).inv_right.mul_right (h₀.mul_right (Commute.refl D.t))
  obtain ⟨he, ha⟩ := D.separate_product orientation simple (fun i => D.fixes_words (hR i))
    l order hP
  exact ⟨he, fun i => ha i (covers i)⟩

/-- The last assertion of Lemma 3.1 in the image of a factor. -/
theorem trivial_of_central {H : Subgroup G} {h k : G} (hk : k ∈ H)
    (gen : H ≤ closure (Set.range fun a : ℤ => (h ^ a)⁻¹ * k * h ^ a * k⁻¹))
    (hc : h ∈ centralizer H) : H = ⊥ := by
  apply bot_unique
  refine gen.trans ((closure_le _).mpr ?_)
  rintro _ ⟨a, rfl⟩
  have c : Commute h k := (show Commute k h from hc k hk).symm
  dsimp only
  rw [(c.zpow_left a).inv_mul_cancel, mul_inv_cancel]
  exact one_mem _

omit [Fintype ι] [LinearOrder ι] in
/-- The collapse step of Theorem 4.1(i), after `V = 1` has been transported
to the surgery group. Here `P = 1` comes from `separate`. -/
theorem collapse {H₀ : Subgroup G} {k₀ V P : G} (hk₀ : k₀ ∈ H₀) (ht : D.t ∈ H₀)
    (gen₀ : H₀ ≤ closure (Set.range fun a : ℤ => (D.t ^ a)⁻¹ * k₀ * D.t ^ a * k₀⁻¹))
    (generate : H₀ ⊔ (⨆ i, D.H i) = ⊤)
    (surgery₀ : V * P * D.t⁻¹ ∈ centralizer H₀) (hV : V = 1) (hP : P = 1) :
    ∀ x : G, x = 1 := by
  rw [hV, hP, one_mul, one_mul] at surgery₀
  have hc₀ : D.t ∈ centralizer H₀ := by
    simpa using (centralizer (H₀ : Set G)).inv_mem surgery₀
  have h₀ := trivial_of_central hk₀ gen₀ hc₀
  have ht' : D.t = 1 := by simpa [h₀] using ht
  have hbot (i : ι) : D.H i = ⊥ := by
    apply trivial_of_central (D.k_mem i) (D.generators i)
    simpa [ht'] using (centralizer (D.H i : Set G)).inv_mem (D.surgery i)
  have htop : (⊥ : Subgroup G) = ⊤ := by simpa [h₀, hbot] using generate
  intro x
  exact Subgroup.mem_bot.mp (show x ∈ (⊥ : Subgroup G) by rw [htop]; exact mem_top x)

end System

end S4Undecidability.Graph
