module

public import S4Undecidability.Last
public import S4Undecidability.SixModel
public import S4Undecidability.Presentation

/-!
# Embedding the path group (Peng §4.3, specialized to §8)

Instead of generating Cᵢ by the list (4.5), take the intersection of the
centralizer of hᵢ and the kernel of the current character. This contains all
the required elements, remains disjoint from ⟨hᵢ⟩ and permits the same
extensions. We can therefore attach the vertices in any order.
-/

public section

namespace S4Undecidability.Tower

open Characters PathSystem Subgroup

abbrev Factor (i : Six.Idx) := PresentedGroup (Six.factorRels i)
abbrev root (i : Six.Idx) : Factor i := PresentedGroup.of .h
abbrev F (i : Vertex) := Factor (some i)

def Adj (i j : Vertex) := j ∈ later i ∨ i ∈ later j

theorem Adj.symm {i j} (e : Adj i j) : Adj j i := Or.symm e

theorem Adj.ne {i j} (e : Adj i j) : i ≠ j := by
  rintro rfl
  cases i <;> simp [Adj, later] at e

variable (R : FreeGroup Bool)

abbrev x (i : Vertex) := base R (gen R i)
abbrev ratio (i : Vertex) := t R * (x R i)⁻¹

theorem Adj.comm {i j} (e : Adj i j) : Commute (x R i) (x R j) := by
  rcases e with e | e
  · exact (edge R i j e).map _
  · exact (edge R j i e).symm.map _

/-- Invariant after attaching S. The maps at unattached indices are
irrelevant. Only the characters of the remaining vertices must survive. -/
structure Stage (S : Set Vertex) where
  E : Type
  [group : Group E]
  j : E₀ R →* E
  inj : Function.Injective j
  f : ∀ i, F i →* E
  vertex : ∀ i ∈ S, f i (root (some i)) = j (x R i)
  surgery : ∀ i ∈ S, ∀ y, Commute (f i y) (j (ratio R i))
  labels : ∀ i ∈ S, ∀ y, Commute (f i y) (j (base R (lab R i)))
  neighbor : ∀ i ∈ S, ∀ k, Adj i k → ∀ y, Commute (f i y) (j (x R k))
  edges : ∀ i ∈ S, ∀ k ∈ S, Adj i k → ∀ y z, Commute (f i y) (f k z)
  chars : ∀ r ∉ S, ∃ μ : E →* Multiplicative ℤ,
    (∀ g, μ (j g) = ψ R r g) ∧ ∀ i ∈ S, ∀ y, μ (f i y) = 1

attribute [instance] Stage.group

def initial : Stage R ∅ where
  E := E₀ R
  j := MonoidHom.id _
  inj := Function.injective_id
  f _ := 1
  vertex := by simp
  surgery := by simp
  labels := by simp
  neighbor := by simp
  edges := by simp
  chars r _ := ⟨ψ R r, fun _ => rfl, by simp⟩

variable {R} {S : Set Vertex}

/-- One step of the internal direct product and character induction (Lemma 4.3). -/
theorem insert_vertex (D : Stage R S) (a : Vertex) (ha : a ∉ S)
    (inf : ¬ IsOfFinOrder (root (some a))) : Nonempty (Stage R (insert a S)) := by
  classical
  obtain ⟨μ, hμ, kill⟩ := D.chars a ha
  let C := centralizer ({D.j (x R a)} : Set D.E) ⊓ μ.ker
  have mem (c : D.E) (hc : Commute c (D.j (x R a))) (hz : μ c = 1) : c ∈ C :=
    ⟨mem_centralizer_singleton_iff.mpr hc, hz⟩
  have sep (n : ℤ) (hn : D.j (x R a) ^ n ∈ C) : n = 0 := by
    have h : μ (D.j (x R a) ^ n) = 1 := hn.2
    rw [map_zpow, hμ, x, ψ_self] at h
    simpa using congrArg Multiplicative.toAdd h
  let A := Attach.attach (D.j (x R a)) (root (some a)) C
    (fun _ hc => (mem_centralizer_singleton_iff.mp hc.1).symm) sep
    (fun _ he => injective_zpow_iff_not_isOfFinOrder.mpr inf
      (he.trans (zpow_zero _).symm))
  let f : ∀ i, F i →* A.carrier :=
    Function.update (fun i => A.left.comp (D.f i)) a A.right
  have new : f a = A.right := Function.update_self _ _ _
  have old (i) (hi : i ∈ S) : f i = A.left.comp (D.f i) :=
    Function.update_of_ne (show i ≠ a by rintro rfl; contradiction) _ _
  have against (k) (hk : k ∈ S) (e : Adj a k) (y : F a) (z : F k) :
      Commute (f a y) (f k z) := by
    rw [new, old k hk, MonoidHom.comp_apply]
    exact A.commute y _ (mem _ (D.neighbor k hk a e.symm z) (kill k hk z))
  refine ⟨{ E := A.carrier
            j := A.left.comp D.j
            inj := A.left_inj.comp D.inj
            f := f
            vertex := ?_
            surgery := ?_
            labels := ?_
            neighbor := ?_
            edges := ?_
            chars := ?_ }⟩
  · rintro i (rfl | hi)
    · rw [new]; exact A.identify.symm
    · rw [old i hi, MonoidHom.comp_apply, D.vertex i hi]; rfl
  · rintro i (rfl | hi) y
    · rw [new]
      apply A.commute
      apply mem
      · exact ((t_commute R _).mul_left (Commute.inv_left_self _)).map _
      · rw [hμ]; exact ψ_ratio R _
    · rw [old i hi]; exact (D.surgery i hi y).map A.left
  · rintro i (rfl | hi) y
    · rw [new]
      apply A.commute
      apply mem
      · exact ((commute_label R _).symm.map (base R)).map D.j
      · rw [hμ, ψ_lab]
    · rw [old i hi]; exact (D.labels i hi y).map A.left
  · rintro i (rfl | hi) k e y
    · rw [new]
      apply A.commute
      apply mem
      · exact (Adj.comm R e.symm).map _
      · rw [hμ]; exact ψ_other R e.ne
    · rw [old i hi]; exact (D.neighbor i hi k e y).map A.left
  · rintro i (rfl | hi) k (rfl | hk) e y z
    · exact (e.ne rfl).elim
    · exact against _ hk e y z
    · exact (against _ hi e.symm z y).symm
    · rw [old i hi, old k hk]; exact (D.edges i hi k hk e y z).map A.left
  · intro r hr
    obtain ⟨hne, hr'⟩ := not_or.mp (mt Set.mem_insert_iff.mpr hr)
    obtain ⟨χ, hχ, zero⟩ := D.chars r hr'
    obtain ⟨ν, left, right⟩ := A.extend χ ((hχ _).trans (ψ_other R hne))
    refine ⟨ν, fun g => (left _).trans (hχ g), ?_⟩
    rintro i (rfl | hi) y
    · rw [new, right]
    · rw [old i hi, MonoidHom.comp_apply, left, zero i hi]

theorem all_vertices (inf : ∀ i, ¬ IsOfFinOrder (root (some i))) :
    Nonempty (Stage R Set.univ) := by
  have h (s : Set Vertex) (hs : s.Finite) : Nonempty (Stage R s) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨initial R⟩
    | insert ha _ ih => exact insert_vertex ih.some _ ha (inf _)
  exact h _ Set.finite_univ

/-- Theorem 4.1(ii) for the explicit presentation in §8. -/
theorem embedding (inf : ∀ i, ¬ IsOfFinOrder (root i))
    (V : FreeGroup Vertex) (hv : ¬ IsOfFinOrder (proj R V)) :
    Function.Injective (Six.fromPath R V) := by
  obtain ⟨D⟩ := all_vertices (R := R) (fun i => inf (some i))
  let A := Last.attach R D.j D.inj (proj R V) hv (root none) (inf none)
  let maps : ∀ i, Factor i →* A.carrier
    | none => A.right
    | some i => A.left.comp (D.f i)
  refine SixModel.fromPath_injective R V (A.left.comp D.j) (A.left_inj.comp D.inj) maps
    A.identify.symm ?_ ?_ ?_ ?_ ?_
  · intro i
    exact congrArg A.left (D.vertex i (Set.mem_univ _))
  · intro i y
    exact (D.surgery i (Set.mem_univ _) y).map A.left
  · intro i y
    exact (D.labels i (Set.mem_univ _) y).map A.left
  · intro i k h y z
    exact (D.edges i (Set.mem_univ _) k (Set.mem_univ _) (.inl h) y z).map A.left
  · intro y
    exact A.commute y _ (Subgroup.mem_zpowers _)

end S4Undecidability.Tower
