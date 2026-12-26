module

public import S4Undecidability.Solid

/-!
# Basepoint changes in a gluing square

Reading a loop directly in a chart or through the inclusion of an overlap
gives conjugate elements. The paths chosen by van Kampen need not be the
paths used to mark the boundary circles.
-/

public section

namespace S4Undecidability.Transport

open OAI.AlgebraicTopology.VanKampen
open Path.Homotopic.Quotient (trans_assoc)

variable {A B D X : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace X]

/-- The conjugator follows the chart image of the chosen base paths and
returns along the path used to read the loop in the model space. -/
theorem compare (u : C(X,A)) (f : C(A,B)) (g : C(B,D))
    {x : X} {a : A} {b : B} {d : D} (h : a = u x)
    (s : Arrow b (f a)) (r : Arrow d (g b)) (p : Path x x)
    (l : Arrow d d) (w : Arrow d (g (f (u x))))
    (hw : l = w ▷ Path.Homotopic.Quotient.mk
      (p.map (g.continuous.comp (f.continuous.comp u.continuous))) ▷ w.symm) :
    IsConj (toLoop l) (mapBasedLoops g r (mapBasedLoops f s
      (toLoop (Path.Homotopic.Quotient.mk ((p.map u.continuous).cast h h))))) := by
  subst a l
  refine isConj_iff.mpr ⟨toLoop (r ▷ s.map g ▷ w.symm), ?_⟩
  apply toPathClass_injective
  simp [trans_assoc, ← Path.Homotopic.Quotient.mk_map]

end S4Undecidability.Transport
