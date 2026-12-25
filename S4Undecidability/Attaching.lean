module

public import S4Undecidability.Solid
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Explicit attaching maps for Peng §3

Coordinates on the input torus are longitude, meridian; on the output
torus they are boundary loop of the surface, circle fiber. The second
column is therefore the prescribed slope. The matrices below have
determinant -1. We check the actual induced windings of a meridian loop.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Attaching

open Solid Pants Lift.Letter

structure MatrixData where
  c : ℤ
  a : ℤ
  d : ℤ
  b : ℤ
  det : c * b - d * a = -1

abbrev Torus := T × T

def glue (m : MatrixData) : Torus ≃ₜ Torus where
  toFun x := (m.c • x.1 + m.a • x.2, m.d • x.1 + m.b • x.2)
  invFun x := (m.a • x.2 - m.b • x.1, m.d • x.1 - m.c • x.2)
  left_inv := by
    rintro ⟨x,y⟩
    have h : m.a * m.d - m.b * m.c = 1 := by linear_combination -m.det
    apply Prod.ext <;> dsimp only
    · calc
        _ = (m.a * m.d - m.b * m.c) • x := by module
        _ = x := by rw [h, one_smul]
    · calc
        _ = (m.a * m.d - m.b * m.c) • y := by module
        _ = y := by rw [h, one_smul]
  right_inv := by
    rintro ⟨x,y⟩
    have h : m.a * m.d - m.b * m.c = 1 := by linear_combination -m.det
    apply Prod.ext <;> dsimp only
    · calc
        _ = (m.a * m.d - m.b * m.c) • x := by module
        _ = x := by rw [h, one_smul]
    · calc
        _ = (m.a * m.d - m.b * m.c) • y := by module
        _ = y := by rw [h, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {q : ℕ} (prime : q.Prime) (hq : 7 ≤ q)

/-- The third column choice uses the same Bézout identity that enters
the abelianization matrix of the filled group. -/
def filling (prime : q.Prime) (hq : 7 ≤ q) : Port → MatrixData
  | .first => ⟨1,2,0,-1,by decide⟩
  | .second => ⟨-1,3,0,1,by decide⟩
  | .third =>
    let ε := (q : ℤ) + 6 * Lift.slope q
    ⟨6*ε,q,ε,-Lift.slope q,by
      have h : ε = 1 ∨ ε = -1 := Lift.slope_sign prime hq
      calc
        _ = -(ε*ε) := by unfold ε; ring
        _ = -1 := by rcases h with e | e <;> rw [e] <;> norm_num⟩

/-- Integer combination witnessing primitivity of the specified slope. -/
theorem primitive (m : MatrixData) : m.d * m.a + (-m.c) * m.b = 1 := by
  linear_combination -m.det

def loop (n : ℤ) : Path (0 : T) 0 :=
  ⟨⟨fun t => n • ((t : ℝ) : T), by fun_prop⟩, by simp, by simp [AddCircle.coe_period]⟩

theorem winding_loop (n : ℤ) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦loop n⟧) = n := by
  have h := AddCircle.windingNumber_eq_div (loop n)
    (⟨fun t => n • (t : ℝ), by fun_prop⟩ : C(unitInterval, ℝ))
    (by funext t; simp [loop])
  simpa using h

def meridianPath : Path (0 : Torus) 0 :=
  ⟨⟨fun t => (0, ((t : ℝ) : T)), by fun_prop⟩, by simp, by simp [AddCircle.coe_period]⟩

/-- Apply a based attaching homeomorphism to a boundary loop. -/
def applyLoop (m : MatrixData) (p : Path (0 : Torus) 0) : Path (0 : Torus) 0 :=
  ⟨⟨fun t => glue m (p t), by fun_prop⟩, by simp [glue], by simp [glue]⟩

def slopeLoop (m : MatrixData) := applyLoop m meridianPath

def windingPair (p : Path (0 : Torus) 0) : ℤ × ℤ :=
  (AddCircle.windingNumber (FundamentalGroup.fromPath ⟦p.map continuous_fst⟧),
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦p.map continuous_snd⟧))

theorem windings (m : MatrixData) : windingPair (slopeLoop m) = (m.a,m.b) := by
  have ha : (slopeLoop m).map continuous_fst = loop m.a := by
    ext t; simp [slopeLoop, applyLoop, meridianPath, glue, loop]
  have hb : (slopeLoop m).map continuous_snd = loop m.b := by
    ext t; simp [slopeLoop, applyLoop, meridianPath, glue, loop]
  rw [windingPair, ha, hb]
  exact Prod.ext (winding_loop m.a) (winding_loop m.b)

def boundaryLetter : Port → Lift.Letter
  | .first => k
  | .second => l
  | .third => h

def peripheral (i : Port) (w : ℤ × ℤ) : Pants.Product :=
  images (boundaryLetter i) ^ w.1 * images f ^ w.2

/-- Reading the actual image path in the surface/fiber coordinates
recovers each of the three relators with the required signs. -/
theorem reads_slope (i : Port) :
    peripheral i (windingPair (slopeLoop (filling prime hq i))) =
      Pants.read (slopeWord q (Lift.slope q) i) := by
  rw [windings]
  cases i <;> simp [peripheral, boundaryLetter, filling, slopeWord, Pants.read, zpow_neg]

theorem meridian_windings : windingPair meridianPath = (0,1) := by
  have ha : meridianPath.map continuous_fst = loop 0 := by
    ext t; simp [meridianPath, loop]
  have hb : meridianPath.map continuous_snd = loop 1 := by
    ext t; simp [meridianPath, loop]
  rw [windingPair, ha, hb]
  exact Prod.ext (winding_loop 0) (winding_loop 1)

open OAI.AlgebraicTopology.VanKampen

variable {Y : Type} [TopologicalSpace Y] (P : StarCover Port Unit Y)
  (d : Solid.Charts P)

/-- A representative in the overlap, specified by two winding numbers.
The collar interval contributes no loop coordinate. -/
def inCollar (i : Port) (p : Path (0 : Torus) 0) : P.OverlapGroup i P.preferred :=
  (Solid.coordinates (d.collar i) (P.overlapBasepoint i P.preferred)).symm
    (Multiplicative.ofAdd (windingPair p).1, Multiplicative.ofAdd (windingPair p).2)

theorem inCollar_meridian (i : Port) :
    inCollar P d i meridianPath =
      Solid.meridian (d.collar i) (P.overlapBasepoint i P.preferred) := by
  rw [inCollar, meridian_windings]
  rfl

/-- The angular gluing rule in traversal order. The actual meridian generator
is free to be reversed: its inverse generates exactly the same kernel.
This is useful when converting from an opposite-group convention. -/
def Matches (prime : q.Prime) (hq : 7 ≤ q) (e : Pants.Product ≃* P.CenterGroup) :=
  ∀ i p, let a := e (peripheral i (windingPair (applyLoop (filling prime hq i) p)))
         let b := P.left i P.preferred (inCollar P d i p)
         IsConj a b ∨ IsConj a b⁻¹

/-- Compute the fundamental group under the peripheral coordinate rule;
no relator equality or kernel calculation is an input to this theorem. -/
theorem group_of_gluing (e : Pants.Product ≃* P.CenterGroup)
    (matchCharts : Matches P d prime hq e) :
    Nonempty (FundamentalGroup Y P.basepoint ≃* Lift.FillingGroup q (Lift.slope q)) := by
  have maps (i : Port) := Solid.boundary (d.collar i) (d.tube i)
    (P.rightInclusion i P.preferred) (d.angle i) _ _ (P.rightPath i P.preferred)
  apply Pants.filling_group P e q (Lift.slope q) (fun i => (maps i).1)
  intro i
  have h := matchCharts i meridianPath
  dsimp only at h
  rw [inCollar_meridian] at h
  change IsConj (e (peripheral i (windingPair (slopeLoop (filling prime hq i))))) _ ∨
    IsConj (e (peripheral i (windingPair (slopeLoop (filling prime hq i))))) _ at h
  rw [reads_slope] at h
  rcases h with h | h
  · exact ⟨_,(maps i).2,h⟩
  · refine ⟨(Solid.meridian (d.collar i) (P.overlapBasepoint i P.preferred))⁻¹, ?_, ?_⟩
    · rw [Subgroup.zpowers_inv]; exact (maps i).2
    · rw [map_inv]; exact h

end S4Undecidability.Attaching

end
