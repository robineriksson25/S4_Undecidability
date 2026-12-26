module

public import S4Undecidability.Seams
import Mathlib.Tactic.Linarith

/-!
# The open pair of pants as a twice-punctured plane

Remove (−1,0) and (1,0). Slit the plane downwards from each puncture to
get one open patch and upwards to get the other. A patch retracts vertically
onto a horizontal line on its uncut side. Their intersection consists of
three disjoint vertical strips. Application of the marked van Kampen result
in Seams gives the boundary words in a concrete space.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Plane

open Set Seams Seams.Seam OAI.AlgebraicTopology.VanKampen

abbrev E := ℝ × ℝ

def clear (x : ℝ) := x ≠ -1 ∧ x ≠ 1

def domain : Set E := {p | clear p.1 ∨ p.2 ≠ 0}

abbrev Surface := ↥domain

theorem domain_eq : domain = ({(-1,0),(1,0)} : Set E)ᶜ := by
  ext p
  simp only [domain, clear, mem_ofPred_eq, mem_compl_iff, mem_insert_iff,
    mem_singleton_iff, Prod.ext_iff, ne_eq]
  tauto

theorem open_domain : IsOpen domain := by
  rw [domain_eq]
  exact (Set.finite_singleton _ |>.insert _).isClosed.isOpen_compl

def patch (s : ℝ) : Set E := {p | clear p.1 ∨ 0 < s*p.2}

theorem open_patch (s : ℝ) : IsOpen (patch s) :=
  ((isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_fst continuous_const)).union
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd))

theorem patch_sub (s : ℝ) : patch s ⊆ domain := by
  rintro p (h | h)
  · exact .inl h
  · exact .inr fun e => by rw [e, mul_zero] at h; exact (lt_irrefl _ h)

/-- Straight interpolation is safe in the vertical direction. A direct
contraction to one point could cross a slit. -/
theorem contract_patch (s : ℝ) (hs : s ≠ 0) : ContractibleSpace (patch s) := by
  have pos : 0 < s*s := mul_self_pos.mpr hs
  let line : C(ℝ,patch s) :=
    ⟨fun x => ⟨(x,s), Or.inr pos⟩, by fun_prop⟩
  let fst : C(patch s,ℝ) := ⟨fun p => p.val.1, by fun_prop⟩
  have inside (p : patch s) (t : unitInterval) :
      (p.val.1, (1 - (t : ℝ))*p.val.2 + (t : ℝ)*s) ∈ patch s := by
    rcases p.property with h | h
    · exact .inl h
    · right
      change 0 < s * ((1 - (t : ℝ))*p.val.2 + (t : ℝ)*s)
      rw [mul_add, mul_left_comm s (1 - (t : ℝ)), mul_left_comm s (t : ℝ)]
      rcases eq_or_lt_of_le t.property.1 with ht | ht
      · simpa [← ht] using h
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr t.property.2) h.le) (mul_pos ht pos)
  have hom : (ContinuousMap.id ↥(patch s)).Homotopic (line.comp fst) := by
    refine ⟨⟨⟨fun p => ⟨_, inside p.2 p.1⟩, ?_⟩, ?_, ?_⟩⟩
    · fun_prop
    · intro p; apply Subtype.ext; simp
    · intro p; apply Subtype.ext; simp [line, fst]
  obtain ⟨z,hz⟩ := id_nullhomotopic ℝ
  exact (contractible_iff_id_nullhomotopic _).mpr
    ⟨line z, hom.trans (.comp (.refl line) (.comp hz (.refl fst)))⟩

def region : Seam → Set ℝ
  | a => Iio (-1)
  | b => Ioo (-1) 1
  | c => Ioi 1

def strip (i : Seam) : Set E := region i ×ˢ univ

theorem regions (x : ℝ) : (∃ i, x ∈ region i) ↔ clear x := by
  constructor
  · rintro ⟨i,hi⟩
    cases i <;> simp [region,clear] at * <;> constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    rcases lt_or_gt_of_ne h₁ with l | l
    · exact ⟨a,l⟩
    rcases lt_or_gt_of_ne h₂ with u | u
    · exact ⟨b,l,u⟩
    · exact ⟨c,u⟩

theorem apart {i j : Seam} (h : i ≠ j) {x : ℝ}
    (hi : x ∈ region i) (hj : x ∈ region j) : False := by
  cases i <;> cases j <;> simp [region] at * <;> linarith

theorem strip_sub (i : Seam) (s : ℝ) : strip i ⊆ patch s :=
  fun p hp => .inl ((regions p.1).mp ⟨i,hp.1⟩)

def sample : Seam → ℝ
  | a => -2
  | b => 0
  | c => 2

theorem sample_mem (i : Seam) : (sample i,0) ∈ strip i := by
  cases i <;> norm_num [sample, strip, region]

theorem contract_strip (i : Seam) : ContractibleSpace (strip i) := by
  have h : Convex ℝ (region i) := by
    cases i
    · exact convex_Iio _
    · exact convex_Ioo _ _
    · exact convex_Ioi _
  exact (h.prod convex_univ).contractibleSpace ⟨_,sample_mem i⟩

def restrict (W : Set E) : Set Surface := Subtype.val ⁻¹' W

def unwrap (W : Set E) (hw : W ⊆ domain) : ↥(restrict W) ≃ₜ W where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,hw p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem patch_sc (s : ℝ) (hs : s ≠ 0) : SimplyConnectedSpace (restrict (patch s)) := by
  have := contract_patch s hs
  exact (unwrap _ (patch_sub s)).toHomotopyEquiv.simplyConnectedSpace

theorem strip_pc (i : Seam) : PathConnectedSpace (restrict (strip i)) := by
  have := contract_strip i
  have := (unwrap _ ((strip_sub i 1).trans (patch_sub 1))).contractibleSpace
  infer_instance

def cross (i : Seam) : restrict (strip i) :=
  ⟨⟨_,patch_sub 1 (strip_sub i 1 (sample_mem i))⟩,sample_mem i⟩

def cover : StarCover Unit Seam Surface := by
  have U := patch_sc 1 one_ne_zero
  have V := patch_sc (-1) (by norm_num)
  have incl (i : Seam) (s : ℝ) : restrict (strip i) ⊆ restrict (patch s) :=
    fun _ h => strip_sub i s h
  refine
    { U := restrict (patch 1)
      V := fun _ => restrict (patch (-1))
      E := fun _ i => restrict (strip i)
      center := inclusion (incl b 1) (cross b)
      sideBasepoint := fun _ => inclusion (incl b (-1)) (cross b)
      overlapBasepoint := fun _ i => cross i
      overlap_subset_left := fun _ i => incl i 1
      overlap_subset_right := fun _ i => incl i (-1)
      common := ?_
      cover := ?_
      disjoint_sides := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      disjoint_overlaps := ?_
      openU := (open_patch 1).preimage continuous_subtypeVal
      openV := fun _ => (open_patch (-1)).preimage continuous_subtypeVal
      openE := ?_
      connU := inferInstance
      connV := fun _ => inferInstance
      connE := fun _ i => strip_pc i
      preferred := b
      leftPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧
      rightPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧ }
  · intro p _ h₁ h₂
    have clear' : clear p.val.1 := by
      rcases h₁ with h | h
      · exact h
      rcases h₂ with k | k
      · exact k
      linarith
    obtain ⟨i,hi⟩ := (regions _).mpr clear'
    exact ⟨i, hi, mem_univ _⟩
  · intro p
    rcases p.property with h | h
    · exact .inl (.inl h)
    rcases lt_or_gt_of_ne h with hy | hy
    · exact .inr ⟨(), .inr (by linarith)⟩
    · exact .inl (.inr (by linarith))
  · intro _ i j hij
    exact Set.disjoint_left.mpr fun p hi hj => apart hij (x := p.val.1) hi.1 hj.1
  · intro _ i
    have h : IsOpen (region i) := by cases i; exact isOpen_Iio; exact isOpen_Ioo; exact isOpen_Ioi
    exact (h.prod isOpen_univ).preimage continuous_subtypeVal

theorem marked : ∃ e : Loops Surface cover.basepoint ≃* FreeGroup Bool,
    ∀ i, e (cuff cover i) = (Pants.images (Attaching.boundaryLetter i)).1 :=
  free_basis cover (patch_sc 1 one_ne_zero) (patch_sc (-1) (by norm_num))

def groupAt (x : Surface) : FundamentalGroup Surface x ≃* FreeGroup Bool :=
  Seams.surface cover (patch_sc 1 one_ne_zero) (patch_sc (-1) (by norm_num)) x

/-- Filling the concrete twice-punctured plane times a circle now requires
the solid-torus charts and their peripheral attachment rule, not a separate
hypothesis about the fundamental group of the surface. -/
theorem filled {Y : Type} [TopologicalSpace Y] (Q : StarCover Pants.Port Unit Y)
    (d : Solid.Charts Q) (chart : Q.U ≃ₜ (Surface × Solid.T))
    {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q)
    (attach : Attaching.Matches Q d prime hq
      (Solid.center Q chart (groupAt (chart Q.center).1))) :
    Nonempty (FundamentalGroup Y Q.basepoint ≃* Lift.FillingGroup q (Lift.slope q)) :=
  Seams.filled cover Q d chart (patch_sc 1 one_ne_zero) (patch_sc (-1) (by norm_num))
    prime hq attach

end S4Undecidability.Plane

end
