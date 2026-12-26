module

public import S4Undecidability.Polar
import Mathlib.Tactic.Ring

/-!
# The circle coordinates of the three marked ends

The two small circles are oriented counterclockwise, starting on the left.
The large circle is clockwise, starting on the right. We check that the
loop of winding one in each oriented chart is exactly the concatenation
of the two arcs used in the seam calculation.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Oriented

open Solid Plane Cuffs Polar Pants Real Seams OAI.AlgebraicTopology.VanKampen

def halfTurn : T ≃ₜ T where
  toFun x := x + ((1/2 : ℝ) : T)
  invFun x := x - ((1/2 : ℝ) : T)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def orient : Port → T ≃ₜ T
  | .first | .second => halfTurn
  | .third => Homeomorph.neg T

def orientedChart (i : Port) : T × Radius i ≃ₜ ↥(restrict (annulus i)) :=
  ((orient i).prodCongr (Homeomorph.refl _)).trans (Polar.chart i)

def level (i : Port) : Radius i := ⟨radius i, by cases i <;> norm_num [interval,radius]⟩

def around (i : Port) : C(T, Surface) :=
  ⟨fun x => (orientedChart i (x,level i)).val, by fun_prop⟩

theorem around_injective (i : Port) : Function.Injective (around i) := by
  intro x y h
  exact congrArg Prod.fst ((orientedChart i).injective (Subtype.ext h))

private theorem angular (t : ℝ) :
    ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) (t : T) : Circle) : ℂ) =
      (cos (2 * π * t) : ℂ) + (sin (2 * π * t) : ℂ) * Complex.I := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem formula (i : Port) (t : ℝ) :
    (around i (t : T)).val =
      (center i + dx i * cos (2*π*t), -(radius i) * sin (2*π*t)) := by
  change fromPolar i (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)
    (orient i (t : T)), level i) = _
  have hh : halfTurn (t : T) = ((t + 1/2 : ℝ) : T) := (AddCircle.coe_add _ _ _).symm
  have hn : Homeomorph.neg T (t : T) = ((-t : ℝ) : T) := (AddCircle.coe_neg _).symm
  have he : 2 * π * (t + 1/2) = 2 * π * t + π := by ring
  cases i <;> simp only [orient, hh, hn, fromPolar, angular, he, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;>
    simp [level, radius, Cuffs.center, dx, Real.cos_add_pi, Real.sin_add_pi] <;>
    ring

def bottomArc (i : Port) : Path (start i).val (stop i).val :=
  (Cuffs.path i (-1) (by norm_num)).map continuous_subtypeVal

def topArc (i : Port) : Path (start i).val (stop i).val :=
  (Cuffs.path i 1 one_ne_zero).map continuous_subtypeVal

theorem starts (i : Port) : around i 0 = (start i).val := by
  apply Subtype.ext
  simpa [startX, start, point] using formula i 0

/-- Exact parametrization, with no homotopy adjustment for traversal speed. -/
theorem traverse (i : Port) :
    ((Attaching.loop 1).map (around i).continuous).cast (starts i).symm (starts i).symm =
      (bottomArc i).trans (topArc i).symm := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [Path.trans_apply]
  change (around i ((1 : ℤ) • ((t : ℝ) : T))).val = _
  rw [one_smul, formula]
  split
  · rename_i ht
    change _ = arc i (-1) ⟨2 * (t : ℝ), _⟩
    simp only [arc, neg_one_mul, show π * (2 * t.val) = 2 * π * t.val by ring]
  · rename_i ht
    change _ = (Cuffs.center i + dx i * cos (π * (1 - (2 * t.val - 1))),
      1 * radius i * sin (π * (1 - (2 * t.val - 1))))
    rw [show π * (1 - (2 * t.val - 1)) = 2 * π - 2 * π * t.val by ring,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    simp

open Path.Homotopic.Quotient (trans_assoc)

private theorem move_cast {M : Type} [TopologicalSpace M] {x y z : M} (p : Arrow x y)
    (h : z = y) (l : Arrow z z) :
    p.cast rfl h ▷ l ▷ (p.cast rfl h).symm =
      p ▷ l.cast h.symm h.symm ▷ p.symm := by
  subst z; simp

def lead (i : Port) : Arrow cover.basepoint (around i 0) :=
  ((stem i).map (into cover.U)).cast rfl (starts i)

def includeCircle (i : Port) : Loops T 0 →* Loops Surface cover.basepoint :=
  mapBasedLoops (around i) (lead i)

def once : Loops T 0 := toLoop (Path.Homotopic.Quotient.mk (Attaching.loop 1))

theorem once_eq (i : Port) : includeCircle i once = cuff cover i := by
  rw [← based_eq]
  apply toPathClass_injective
  erw [includeCircle, toPathClass_mapBasedLoops, once, toPathClass_toLoop, lead,
    move_cast]
  have hx := congrArg Path.Homotopic.Quotient.mk (traverse i)
  rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hx
  erw [hx]
  erw [trans_assoc]
  rfl

def degree : Loops T 0 ≃* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (0 : T)).op.trans MulOpposite.opMulEquiv.symm

theorem degree_once : degree once = Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (Attaching.winding_loop 1)

/-- The induced homomorphism from each cuff, evaluated on every loop.
The sign is fixed by the chart, rather than left up to inversion. -/
theorem peripheral (i : Port) (z : Loops T 0) :
    includeCircle i z = cuff cover i ^ (degree z).toAdd := by
  have eq : z = once ^ (degree z).toAdd := by
    apply degree.injective
    rw [map_zpow, degree_once, ← ofAdd_zsmul]
    simp
  exact (congrArg (includeCircle i) eq).trans (by rw [map_zpow, once_eq])

theorem marked_windings :
    ∃ e : Loops Surface cover.basepoint ≃* FreeGroup Bool, ∀ i z,
      e (includeCircle i z) = (images (Attaching.boundaryLetter i)).1 ^ (degree z).toAdd := by
  obtain ⟨e,h⟩ := Plane.marked
  exact ⟨e,fun i z => by rw [peripheral, map_zpow, h]⟩

end S4Undecidability.Oriented

end
