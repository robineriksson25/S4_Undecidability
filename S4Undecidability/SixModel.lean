module

public import S4Undecidability.Six
public import S4Undecidability.Characters

/-!
# Detecting the path group through the six-factor presentation (Peng §4.3)

The representation of the surgery group need not itself be faithful. Its
composite with the vertex map agrees on all of K with the given embedding
through E₀. We verify the defining relators including the product P.
-/

@[expose] public section

namespace S4Undecidability.SixModel

open PathSystem Characters

variable (R : FreeGroup Bool) (V : FreeGroup Vertex) {M : Type} [Group M]
  (j : E₀ R →* M) (hj : Function.Injective j)
  (F : ∀ i : Six.Idx, PresentedGroup (Six.factorRels i) →* M)
  (ht : F none (PresentedGroup.of .h) = j (t R))
  (hh : ∀ i, F (some i) (PresentedGroup.of .h) = j (base R (gen R i)))
  (hratio : ∀ i y, Commute (F (some i) y) (j (t R * (base R (gen R i))⁻¹)))
  (hlab : ∀ i y, Commute (F (some i) y) (j (base R (lab R i))))
  (hedge : ∀ i k, k ∈ later i → ∀ y z, Commute (F (some i) y) (F (some k) z))
  (hlast : ∀ y, Commute (F none y) (j (base R (proj R V) * (t R)⁻¹)))

/-- Evaluate the free letters of the six presentations using their factor maps. -/
def letters (a : Six.Alphabet) : M := F a.1 (PresentedGroup.of a.2)

def evaluate : FreeGroup Six.Alphabet →* M := FreeGroup.lift (letters F)

theorem on_factor (i : Six.Idx) (r : FreeGroup Lift.Letter) :
    evaluate F (FreeGroup.map (Prod.mk i) r) = F i (PresentedGroup.mk (Six.factorRels i) r) := by
  have e : (evaluate F).comp (FreeGroup.map (Prod.mk i)) =
      (F i).comp (PresentedGroup.mk (Six.factorRels i)) := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply, FreeGroup.map.of, evaluate, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun e r

include hh in
theorem on_vertices (w : FreeGroup Vertex) :
    evaluate F (FreeGroup.lift Six.H w) = j (base R (proj R w)) := by
  have e : (evaluate F).comp (FreeGroup.lift Six.H) = (j.comp (base R)).comp (proj R) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Six.H, evaluate, FreeGroup.lift_apply_of]
    exact hh i
  exact DFunLike.congr_fun e w

include hh hlab hedge in
private theorem piece (i : Vertex) :
    evaluate F (bracket (Six.K i)
      (((later i).map Six.K).prod * FreeGroup.lift Six.H (label R i))) = 1 := by
  rw [map_bracket, map_mul, bracket_eq_one, on_vertices R j F hh]
  have hk (r : Vertex) : evaluate F (Six.K r) = F (some r) (PresentedGroup.of .k) :=
    FreeGroup.lift_apply_of
  rw [hk]
  refine Commute.mul_right ?_ (hlab i _)
  have all (l : List Vertex) (h : ∀ k ∈ l, k ∈ later i) :
      Commute (F (some i) (PresentedGroup.of .k)) (evaluate F (l.map Six.K).prod) := by
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, map_one]; exact Commute.one_right _
    | cons k l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hk]
      exact (hedge i k (h k List.mem_cons_self) _ _).mul_right
        (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
  exact all _ fun _ h => h

private theorem product_lemma (p : FreeGroup Six.Alphabet →* M) (g : Vertex → FreeGroup Six.Alphabet)
    (e : ∀ i, p (g i) = 1) (l : List Vertex) : p (l.map g).prod = 1 := by
  induction l with
  | nil => exact map_one p
  | cons i l ih => rw [List.map_cons, List.prod_cons, map_mul, e, ih, one_mul]

include hh hlab hedge in
/-- Every factor of the ordered product (4.2) maps to the identity. -/
theorem product_eq_one (vs : List Vertex) : evaluate F (Six.productOn R vs) = 1 := by
  unfold Six.productOn
  exact product_lemma (evaluate F) (fun i => bracket (Six.K i)
    (((later i).map Six.K).prod * FreeGroup.lift Six.H (label R i)))
    (piece R j F hh hlab hedge) vs

include ht hh hratio hlab hedge hlast in
theorem valid : ∀ r ∈ Six.rels R V, FreeGroup.lift (letters F) r = 1 := by
  intro r hr
  change evaluate F r = 1
  rcases hr with ⟨i,r,hr,rfl⟩ | ⟨i,x,rfl⟩
  · rw [on_factor, PresentedGroup.one_of_mem hr, map_one]
  · rw [map_bracket, bracket_eq_one]
    apply Commute.symm
    have ht' : evaluate F Six.T = j (t R) :=
      (show evaluate F Six.T = F none (PresentedGroup.of .h) from FreeGroup.lift_apply_of).trans ht
    have hx : evaluate F (FreeGroup.of (i,x)) = F i (PresentedGroup.of x) :=
      FreeGroup.lift_apply_of
    rw [hx]
    cases i with
    | none =>
      rw [Six.B, map_mul, map_mul, on_vertices R j F hh,
        Six.product, product_eq_one R j F hh hlab hedge, mul_one, map_inv, ht', ← map_inv, ← map_mul]
      exact hlast _
    | some i =>
      have hei : evaluate F (Six.H i) = j (base R (gen R i)) :=
        (show evaluate F (Six.H i) = F (some i) (PresentedGroup.of .h)
          from FreeGroup.lift_apply_of).trans (hh i)
      rw [Six.B, map_mul, map_inv, ht', hei, ← map_inv, ← map_mul]
      exact hratio i _

/-- The map ρ in (4.4). -/
def realize : Six.G R V →* M :=
  PresentedGroup.toGroup (valid R V j F ht hh hratio hlab hedge hlast)

include ht hh hratio hlab hedge hlast in
theorem composite (x : Characters.K R) :
    realize R V j F ht hh hratio hlab hedge hlast (Six.fromPath R V x) = j (base R x) := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (Path.pathRels (Path.pathWords 160205) R) x
  rw [Six.fromPath, PathSystem.Realizes.transport, ← Six.map_vertices]
  exact on_vertices R j F hh w

include hj ht hh hratio hlab hedge hlast in
/-- The embedding claim of Theorem 4.1(ii) follows from the factor data;
injectivity of the six factor maps is not needed in this comparison. -/
theorem fromPath_injective : Function.Injective (Six.fromPath R V) := by
  intro x y he
  apply base_injective R
  apply hj
  rw [← composite R V j F ht hh hratio hlab hedge hlast x,
    ← composite R V j F ht hh hratio hlab hedge hlast y, he]

end S4Undecidability.SixModel
