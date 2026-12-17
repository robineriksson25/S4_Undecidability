module

public import S4Undecidability.Factors
public import S4Undecidability.Support

/-!
# Packing the factors into a literal free word (Peng, §§6.2 and 7.2)

We fix an order *before* taking any quotient. The proof that each projected
coordinate has the intended value discards only identities and never interchanges
two letters in a free group.
-/

@[expose] public section

namespace S4Undecidability.Packing

open Slices Support Factors

/-- Write each factor in the common alphabet, without identifying factors. -/
def view : L →* (Index → FreeGroup Primary) :=
  MonoidHom.pi fun r => (FreeGroup.map (@Subtype.val Primary (fun u => residue u = r))).comp
    (Pi.evalMonoidHom (fun i => FreeGroup (Fiber i)) r)

theorem view_apply (w : L) (r : Index) : view w r = FreeGroup.map Subtype.val (w r) := rfl

theorem view_injective : Function.Injective view := by
  intro x y h
  funext r
  exact FreeGroup.map_injective Subtype.val_injective (congrFun h r)

/-- For positive modulus 179 the type of residues is definitionally Fin 179. -/
def positions : List Index := List.finRange 179

/-- The coordinates appear in increasing order of the standard representatives
0,…,178. Unused positions contribute the empty word. -/
def pack (w : L) : FreeGroup Primary :=
  (positions.map fun r => FreeGroup.map Subtype.val (w r)).prod

private theorem prod_single {α G : Type*} [Monoid G] (f : α → G) (a : α)
    (h : ∀ b, b ≠ a → f b = 1) (l : List α) (nd : l.Nodup) (mem : a ∈ l) :
    (l.map f).prod = f a := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    obtain ⟨hb, hnd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp mem with rfl | hl
    · have rest : (l.map f).prod = 1 := by
        apply List.prod_eq_one
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        exact h x (by rintro rfl; contradiction)
      rw [rest, mul_one]
    · rw [h b (by rintro rfl; contradiction), one_mul, ih hnd hl]

/-- Packing is a right inverse to the projection, not asserted to be a homomorphism. -/
@[simp] theorem project_pack (w : L) : project (pack w) = w := by
  funext r
  let f := (Pi.evalMonoidHom (fun i => FreeGroup (Fiber i)) r).comp project
  change f (pack w) = w r
  unfold pack
  rw [← List.prod_map_hom]
  have block (s : Index) :
      f (FreeGroup.map Subtype.val (w s)) =
        Pi.mulSingle (M := fun i => FreeGroup (Fiber i)) s (w s) r := by
    change project (FreeGroup.map Subtype.val (w s)) r = _
    rw [project_fiber]
  have nd : positions.Nodup := List.nodup_finRange 179
  have mem : r ∈ positions := List.mem_finRange r
  rw [prod_single _ r _ _ nd mem]
  · exact (block r).trans (Pi.mulSingle_eq_same _ _)
  · intro s hs
    exact (block s).trans (Pi.mulSingle_eq_of_ne (Ne.symm hs) _)

theorem view_project_pack (w : L) (r : Index) :
    view (project (pack w)) r = FreeGroup.map Subtype.val (w r) := by
  rw [project_pack, view_apply]

private theorem view_project_of (u : Primary) (i : Index) :
    view (project (FreeGroup.of u)) i =
      if i = residue u then FreeGroup.of u else 1 := by
  rw [view_apply, project_of]
  split
  · subst i
    rw [Pi.mulSingle_eq_same]
    simp
  · rename_i h
    rw [Pi.mulSingle_eq_of_ne h, map_one]

/-- An affine permutation moves each entire free factor to the corresponding
residue and acts there by letter renaming. -/
theorem view_project_map (w : FreeGroup Primary) (a b : Primary) (ha : IsUnit a)
    (r : Index) :
    view (project (FreeGroup.map (fun u => a * u + b) w)) (residue a * r + residue b) =
      FreeGroup.map (fun u => a * u + b) (view (project w) r) := by
  induction w with
  | one => simp
  | of u =>
    simp only [FreeGroup.map.of, view_project_of, map_add, map_mul, add_left_inj,
      (ha.map residue).mul_right_inj]
    split <;> simp
  | inv_of u ih => simp only [map_inv, Pi.inv_apply, ih]
  | mul x y hx hy => simp only [map_mul, Pi.mul_apply, hx, hy]

theorem view_project_map_pack (w : L) (a b : Primary) (ha : IsUnit a) (r : Index) :
    view (project (FreeGroup.map (fun u => a * u + b) (pack w))) (residue a * r + residue b) =
      FreeGroup.map (fun x : Fiber r => a * x.val + b) (w r) := by
  rw [view_project_map _ a b ha, view_project_pack, FreeGroup.map.comp]
  rfl

end S4Undecidability.Packing
