module

public import S4Undecidability.Gluing
public import S4Undecidability.Summand

/-!
# Free products and the starting manifold in Proposition 2.1

A connected sum can be described by a central punctured sphere and disjoint
punctured summands. For such a cover the center and the overlaps have trivial
fundamental groups. We use only these facts, with no injectivity assumptions
on the maps of the punctured summands into the ambient space.
-/

public section
noncomputable section

namespace S4Undecidability.Pieces

open OAI.AlgebraicTopology.VanKampen Monoid

variable {ι X : Type} [TopologicalSpace X] (P : StarCover ι Unit X)
    {D : ι → Type} [∀ i, Group (D i)]

/-- A star with simply connected center and overlaps has the free product
of the satellite groups as its fundamental group. -/
theorem free_product (hc : Subsingleton P.CenterGroup)
    (ho : ∀ i, Subsingleton (P.OverlapGroup i P.preferred))
    (e : ∀ i, P.SideGroup i ≃* D i) :
    ∃ F : Loops X P.basepoint ≃* CoprodI D,
      ∀ i x, F (P.fromV i x) = CoprodI.of (e i x) := by
  let g (i : ι) : P.SideGroup i →* CoprodI D := CoprodI.of.comp (e i).toMonoidHom
  have compat : P.Compatible (1 : P.CenterGroup →* CoprodI D) g (fun _ _ => 1) := by
    refine ⟨fun _ => rfl, ?_⟩
    intro i j
    rw [Subsingleton.elim j P.preferred]
    intro x
    rw [(ho i).elim x 1, map_one, map_one, map_one, map_one, map_one]
    rfl
  obtain ⟨out,⟨_,hout,_⟩,_⟩ := StarCover.mapping compat
  let sides (i : ι) := (P.fromV i).comp (e i).symm.toMonoidHom
  let back := CoprodI.lift sides
  have outV (i) (x) : out (P.fromV i x) = CoprodI.of (e i x) :=
    DFunLike.congr_fun (hout i) x
  have backV (i) (y : D i) : back (CoprodI.of y) = P.fromV i ((e i).symm y) :=
    CoprodI.lift_of sides y
  have left : back.comp out = MonoidHom.id _ := by
    apply StarCover.unique_lift (P := P)
    · apply MonoidHom.ext
      intro x
      rw [hc.elim x 1, map_one, map_one]
    · intro i
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply, outV, backV, MulEquiv.symm_apply_apply,
        MonoidHom.id_apply]
    · intro i j
      rw [Subsingleton.elim j P.preferred, P.stableLetter_preferred, map_one, map_one]
  have right : out.comp back = MonoidHom.id _ := by
    apply CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    intro y
    simp only [MonoidHom.comp_apply, backV, outV, MulEquiv.apply_symm_apply,
      MonoidHom.id_apply]
  exact ⟨MonoidHom.toMulEquiv out back left right, outV⟩

/-- Convert Mathlib's product decomposition into the traversal-order group
used internally by the star-cover theorem. The inverse in the first map
accounts for the order of multiplication, not a hypothesis of commutativity. -/
def product_piece (i : Six.Idx) {Y : Type} [TopologicalSpace Y]
    {p : ℝ} [Fact (0 < p)] (x : AddCircle p) (y : Y)
    (h : FundamentalGroup Y y ≃* Eliminate.Factor i) :
    Loops (AddCircle p × Y) (x,y) ≃* Eliminate.Piece i :=
  (MulEquiv.inv' _).symm.trans ((Summand.circleProduct x y).trans
    ((MulEquiv.refl _).prodCongr h))

variable {Y : Type} [TopologicalSpace Y]

/-- The connected-sum and tube covers may use different basepoints. -/
def start (C : StarCover Six.Idx Unit Y) (hc : Subsingleton C.CenterGroup)
    (ho : ∀ i, Subsingleton (C.OverlapGroup i C.preferred))
    (e : ∀ i, C.SideGroup i ≃* Eliminate.Piece i) (y : Y) :
    Loops Y y ≃* Eliminate.Start := by
  have := C.connected
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y C.basepoint).op.trans
    (free_product C hc ho e).choose

/-- The complete π₁ calculation from specified open covers, the groups of
their pieces, and the classes represented by the boundary circles. -/
theorem surgery (C : StarCover Six.Idx Unit Y) (hc : Subsingleton C.CenterGroup)
    (ho : ∀ i, Subsingleton (C.OverlapGroup i C.preferred))
    (e : ∀ i, C.SideGroup i ≃* Eliminate.Piece i)
    (before : StarCover Six.Idx Unit Y) (after : StarCover Six.Idx Unit X)
    (bij : ∀ i, Function.Bijective (before.right i before.preferred))
    (triv : ∀ i, Subsingleton (after.SideGroup i))
    (outside : after.CenterGroup ≃* before.CenterGroup)
    (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)
    (bd : Gluing.Boundaries after
      (outside.trans ((MulEquiv.ofBijective before.fromU
        (Gluing.exterior_bijective before bij)).trans (start C hc ho e before.basepoint)))
      (Eliminate.surgeryWord R V)) :
    Nonempty (FundamentalGroup X after.basepoint ≃* Six.G R V) :=
  Gluing.six before after bij triv outside (start C hc ho e before.basepoint) R V bd

end S4Undecidability.Pieces

end
