module

public import S4Undecidability.PathSystem

/-!
# Initial characters for the path (Peng, §4.3)

All relators in K are commutators, so integer coordinates on the vertex
generators descend to K. At the initial stage E₀ = K × ℤ we add the last
coordinate to each character. We write the target multiplicatively.
-/

@[expose] public section

namespace S4Undecidability.Characters

open PathSystem Path.Vertex

variable (R : FreeGroup Bool)

abbrev K := Path.K (Path.pathWords 160205) R

abbrev proj := PresentedGroup.mk (Path.pathRels (Path.pathWords 160205) R)

def gen (i : Vertex) : K R := PresentedGroup.of i

def lab (i : Vertex) : K R := proj R (label R i)

/-- The directed path edges are relators, with the middle edges reversed. -/
theorem edge (i j : Vertex) (hj : j ∈ later i) : Commute (gen R i) (gen R j) := by
  have aux (a b : Vertex) (hab : bracket (FreeGroup.of a) (FreeGroup.of b) ∈
      Path.pathRels (Path.pathWords 160205) R) : Commute (gen R a) (gen R b) := by
    apply bracket_eq_one.mp
    exact (map_bracket (proj R) _ _).symm.trans (PresentedGroup.one_of_mem hab)
  cases i with
  | orig x =>
    simp only [later, List.mem_singleton] at hj
    subst j
    exact aux _ _ (.inl ⟨x,rfl⟩)
  | copy x =>
    simp only [later, List.mem_singleton] at hj
    subst j
    exact (aux _ _ (.inr (.inr (.inr (.inl ⟨x,rfl⟩))))).symm
  | mid => simp [later] at hj

theorem commute_label (i : Vertex) : Commute (gen R i) (lab R i) := by
  apply bracket_eq_one.mp
  refine (map_bracket (proj R) (FreeGroup.of i) (label R i)).symm.trans
    (PresentedGroup.one_of_mem ?_)
  cases i with
  | orig x => exact .inr (.inl ⟨x,!x,by cases x <;> decide,rfl⟩)
  | copy x => exact .inr (.inr (.inl ⟨x,rfl⟩))
  | mid => exact .inr (.inr (.inr (.inr rfl)))

/-- Comparison by rank avoids imposing an order on the vertex type here. -/
def weight (i j : Vertex) : Multiplicative ℤ :=
  if rank i = rank j then Multiplicative.ofAdd (1 : ℤ) else 1

theorem valid (i : Vertex) :
    ∀ w ∈ Path.pathRels (Path.pathWords 160205) R, FreeGroup.lift (weight i) w = 1 := by
  rintro _ (⟨_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl) <;>
    rw [map_bracket, bracket_eq_one] <;> exact mul_comm _ _

def χ (i : Vertex) : K R →* Multiplicative ℤ := PresentedGroup.toGroup (valid R i)

theorem χ_gen (i j : Vertex) : χ R i (gen R j) = weight i j := PresentedGroup.toGroup.of (valid R i)

@[simp] theorem χ_self (i : Vertex) : χ R i (gen R i) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [χ_gen, weight]

theorem χ_other {i j : Vertex} (h : i ≠ j) : χ R i (gen R j) = 1 := by
  simp [χ_gen, weight, rank_inj.ne h]

/-- The labels at c,d,e are words on the two original letters alone. -/
private theorem zero_on_original {i : Vertex} (hi : ∀ j, i ≠ orig j) (u : FreeGroup Bool) :
    χ R i (proj R (Path.incl u)) = 1 := by
  induction u with
  | one => simp
  | of x =>
    rw [Path.incl, FreeGroup.map.of]
    exact χ_other R (hi x)
  | inv_of _ ih => simp only [map_inv, ih, inv_one]
  | mul _ _ ha hb => simp only [map_mul, ha, hb, mul_one]

/-- Each vertex's own label has zero exponent sum in that vertex.
In particular we need no condition on the word R over b and s here. -/
@[simp] theorem χ_lab (i : Vertex) : χ R i (lab R i) = 1 := by
  cases i with
  | orig x =>
    rw [lab, label, map_mul, map_inv, map_mul, map_inv]
    change χ R (orig x) (gen R (copy (!x))) * (χ R (orig x) (gen R (orig (!x))))⁻¹ = 1
    rw [χ_other R (by simp), χ_other R (by cases x <;> simp), inv_one, one_mul]
  | copy x => exact zero_on_original R (i := copy x) (by simp) _
  | mid => exact zero_on_original R (i := mid) (by simp) _

abbrev E₀ := K R × Multiplicative ℤ

def base : K R →* E₀ R := MonoidHom.inl _ _

theorem base_injective : Function.Injective (base R) := fun _ _ h => congrArg Prod.fst h

def t : E₀ R := (1, Multiplicative.ofAdd (1 : ℤ))

theorem t_commute (x : E₀ R) : Commute (t R) x := by
  show t R * x = x * t R
  exact Prod.ext ((one_mul _).trans (mul_one _).symm) (mul_comm _ _)

/-- The character μᵢ of K × ℤ adds the integer coordinate to χᵢ. -/
def ψ (i : Vertex) : E₀ R →* Multiplicative ℤ :=
  (χ R i).coprod (MonoidHom.id _)

@[simp] theorem ψ_base (i : Vertex) (x : K R) : ψ R i (base R x) = χ R i x := mul_one _

@[simp] theorem ψ_t (i : Vertex) : ψ R i (t R) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [ψ, t]

@[simp] theorem ψ_self (i : Vertex) :
    ψ R i (base R (gen R i)) = Multiplicative.ofAdd (1 : ℤ) := by simp

theorem ψ_other {i j : Vertex} (h : i ≠ j) : ψ R i (base R (gen R j)) = 1 := by
  rw [ψ_base, χ_other R h]

@[simp] theorem ψ_lab (i : Vertex) : ψ R i (base R (lab R i)) = 1 := by simp

@[simp] theorem ψ_ratio (i : Vertex) : ψ R i (t R * (base R (gen R i))⁻¹) = 1 := by
  rw [map_mul, map_inv, ψ_self, ψ_t, mul_inv_cancel]

end S4Undecidability.Characters
