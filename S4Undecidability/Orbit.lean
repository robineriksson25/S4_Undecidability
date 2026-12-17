module

public import S4Undecidability.Code
public import S4Undecidability.Direction
public import S4Undecidability.Packing

/-!
# A single affine orbit detects the word problem (Peng, Proposition 6.2)

The input table is available from the cardinal bound in §6.1. Its numbering
is zero-based: a letter numbered j uses a run of length j+1. The decoder
operates on *witnesses* for the two coordinates in the code subgroup.
Injectivity from Lemma 6.1 ensures that their decoded values are unambiguous.
-/

@[expose] public section

namespace S4Undecidability.Orbit

open Slices Support Placement Direction Factors Packing
open FreeGroup (of)

variable {X : Type} {rels : Set (FreeGroup X)}
  (t : Table rels) (num : Option X ↪ ℕ)

/-- Peng's substitution, on any alphabet of positions. -/
def block {A : Type} (u v : A) : FreeGroup (Option X) →* FreeGroup A :=
  FreeGroup.lift fun x => of u * of v ^ (num x + 1) * of u ^ 40 * of v ^ (num x + 1) * of u

theorem block_map {A B : Type} (f : A → B) (u v : A) (w : FreeGroup (Option X)) :
    FreeGroup.map f (block num u v w) = block num (f u) (f v) w := by
  induction w with
  | one => simp
  | of x => simp [block]
  | inv_of x ih => rw [map_inv, map_inv, ih, map_inv]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul]

def entries : L := fun r =>
  block num (⟨orig r, residue_orig r⟩ : Fiber r) ⟨dest r, residue_dest r⟩ (t.word r)

/-- Literal ordered word, before making the factors commute. -/
def W := pack (entries t num)

/-- Words u(w) also have literal representatives on the primary alphabet. -/
def test (w : FreeGroup X) : FreeGroup Primary :=
  block num 0 179 (bracket (FreeGroup.map some w) (of none))

theorem view_test (w : FreeGroup X) (i : Index) :
    view (project (test num w)) i = if i = 0 then test num w else 1 := by
  let x : Fiber 0 := ⟨0, map_zero _⟩
  let y : Fiber 0 := ⟨179, by decide⟩
  let z := block num x y (bracket (FreeGroup.map some w) (of none))
  have he : test num w = FreeGroup.map Subtype.val z := (block_map num Subtype.val x y _).symm
  rw [he, view_apply, project_fiber]
  split
  · subst i; rw [Pi.mulSingle_eq_same]
  · rename_i h; rw [Pi.mulSingle_eq_of_ne h, map_one]

def moved (a b : Primary) := project (FreeGroup.map (fun u => a * u + b) (W t num))

theorem coordinate {a : Primary} (ha : IsUnit a) (b : Primary) (r : Index) :
    view (moved t num a b) (residue a * r + residue b) =
      block num (a * orig r + b) (a * dest r + b) (t.word r) := by
  rw [moved, W, view_project_map_pack _ _ _ ha]
  exact block_map num (fun x : Fiber r => a * x.val + b) _ _ _

theorem original (r : Index) :
    view (project (W t num)) r = block num (orig r) (dest r) (t.word r) := by
  rw [W, view_project_pack]
  exact block_map num Subtype.val (⟨orig r, residue_orig r⟩ : Fiber r)
    ⟨dest r, residue_dest r⟩ _

section Read

private def symbols {u v : Primary} (h : u ≠ v) :
    FreeGroup (Option X) →* FreeGroup (Code.Symbol Primary) :=
  FreeGroup.lift fun x => of ⟨u,v,h,num x⟩

private theorem encode_symbols {u v : Primary} (h : u ≠ v) (w : FreeGroup (Option X)) :
    Code.encode (symbols num h w) = block num u v w := by
  induction w with
  | one => simp
  | of x => simp [symbols, Code.encode, Code.word, block]
  | inv_of x ih => rw [map_inv, map_inv, ih, map_inv]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul]

variable (rels) in
private noncomputable def readDir (d : Primary) :
    FreeGroup (Code.Symbol Primary) →* Monoid.Coprod (PresentedGroup rels) (Multiplicative ℤ) :=
  FreeGroup.lift fun c =>
    if c.v - c.u = d then
      Function.extend num (fun x => Fresh.extend (PresentedGroup.mk rels) (of x)) (fun _ => 1) c.j
    else 1

private theorem read_symbols (d : Primary) {u v : Primary} (h : u ≠ v)
    (w : FreeGroup (Option X)) :
    readDir rels num d (symbols num h w) =
      if v - u = d then Fresh.extend (PresentedGroup.mk rels) w else 1 := by
  induction w with
  | one => simp
  | of x =>
    simp only [symbols, FreeGroup.lift_apply_of, readDir, num.injective.extend_apply]
  | inv_of x ih => rw [map_inv, map_inv, ih, map_inv]; split <;> simp
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul]; split <;> simp

/-- The pair of decoded images agrees on each orbit generator, so it
agrees on the whole subgroup. No decoder on the ambient free group is assumed. -/
private theorem read_pair {z : L} (hz : z ∈ Z (W t num)) :
    ∃ x y : FreeGroup (Code.Symbol Primary), Code.encode x = view z 0 ∧
      Code.encode y = view z 1 ∧ readDir rels num 179 x = readDir rels num (-179) y := by
  induction hz using Subgroup.closure_induction with
  | one => exact ⟨1, 1, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s,t',hs,ht,he⟩ := hx
    obtain ⟨u,v,hu,hv,hf⟩ := hy
    exact ⟨s*u, t'*v, by simp only [map_mul, Pi.mul_apply, hs, ht, hu, hv, he, hf, and_self]⟩
  | inv x _ hx =>
    obtain ⟨s,t',hs,ht,he⟩ := hx
    exact ⟨s⁻¹,t'⁻¹, by simp only [map_inv, Pi.inv_apply, hs, ht, he, and_self]⟩
  | mem z hz =>
    obtain ⟨a,ha,b,rfl⟩ := hz
    have onto (i : Index) : ∃ r, residue a * r + residue b = i := by
      obtain ⟨r,hr⟩ := (ha.map residue).unit.mulLeft.surjective (i - residue b)
      exact ⟨r, by rw [show residue a * r = i - residue b from hr, sub_add_cancel]⟩
    obtain ⟨r,hr⟩ := onto 0
    obtain ⟨s,hs⟩ := onto 1
    have neq (i : Index) : a * orig i + b ≠ a * dest i + b := by
      rw [ne_eq, add_left_inj, ha.mul_right_inj]
      exact Direction.ne i
    refine ⟨symbols num (neq r) (t.word r), symbols num (neq s) (t.word s), ?_, ?_, ?_⟩
    · rw [encode_symbols]
      exact ((congrArg (view (moved t num a b)) hr.symm).trans (coordinate t num ha b r)).symm
    · rw [encode_symbols]
      exact ((congrArg (view (moved t num a b)) hs.symm).trans (coordinate t num ha b s)).symm
    · rw [read_symbols, read_symbols]
      exact pair_equal t ha hr hs

theorem sound (w : FreeGroup X) (h : project (test num w) ∈ Z (W t num)) :
    PresentedGroup.mk rels w = 1 := by
  obtain ⟨x,y,hx,hy,he⟩ := read_pair t num h
  rw [view_test, ite_eq_left rfl] at hx
  rw [view_test, ite_eq_right (by decide : (1 : Index) ≠ 0)] at hy
  have hn : (0 : Primary) ≠ 179 := by decide
  rw [test, ← encode_symbols num hn] at hx
  rw [Code.encode_injective hx, Code.encode_injective (hy.trans (map_one Code.encode).symm),
    read_symbols, sub_zero, ite_eq_left rfl, map_one] at he
  exact (Fresh.fresh_eq_one_iff _ w).mp he

end Read

section Lift

/-- Translation by minus the representative of the left endpoint. -/
private def translatedWord (r : Index) := view (moved t num 1 (-orig r))

private theorem shifted (r i : Index) :
    translatedWord t num r i =
      block num (orig (i+r) - orig r) (dest (i+r) - orig r) (t.word (i+r)) := by
  simpa only [translatedWord, map_one, map_neg, residue_orig, one_mul,
    add_neg_cancel_right, sub_eq_add_neg] using coordinate t num isUnit_one (-orig r) (i+r)

private theorem two_entries {r : Index} (hr : 44 ≤ r.val ∧ r.val ≤ 84)
    (hp : partner r = r + 1) :
    translatedWord t num r 0 = block num 0 179 (t.word r) ∧
    translatedWord t num r 1 = block num 1 (1-179) (t.word (r+1)) := by
  obtain ⟨h0,h1,h2⟩ := Direction.translate hr hp
  rw [shifted, shifted, zero_add, add_comm (1 : Index) r, sub_self, h0, h1, h2]
  exact ⟨rfl,rfl⟩

theorem complete (w : FreeGroup X) (hw : PresentedGroup.mk rels w = 1) :
    project (test num w) ∈ Z (W t num) := by
  let T := {x | ∃ r : Index, (44 ≤ r.val ∧ r.val ≤ 84) ∧ x = translatedWord t num r}
  have ht : translated T := by
    rintro _ ⟨r,hr,rfl⟩
    refine ⟨r,hr,fun i h => ?_⟩
    rw [shifted, t.support _ h, map_one]
  have hz : T ⊆ (Z (W t num)).map view := by
    rintro _ ⟨r,_,rfl⟩
    refine ⟨moved t num 1 (-orig r), Subgroup.subset_closure ?_, rfl⟩
    exact ⟨1,isUnit_one,-orig r,rfl⟩
  suffices view (project (test num w)) ∈ (Z (W t num)).map view by
    obtain ⟨x,hx,he⟩ := this
    exact view_injective he ▸ hx
  refine lift_and_clear ((block num (0 : Primary) 179).comp (FreeGroup.map some))
    ((block num (1 : Primary) (1-179)).comp (FreeGroup.map some)) _ ht hz ?_ ?_
    (Subgroup.mem_map_of_mem view (project_mem (W t num))) ?_ hw ?_ ?_
  · intro x
    obtain ⟨r,hr,hp,hl,hr'⟩ := t.diag x
    refine ⟨translatedWord t num r, ⟨r,hr,rfl⟩, ?_⟩
    simpa only [hl, hr', MonoidHom.comp_apply, FreeGroup.map.of] using two_entries t num hr hp
  · intro d hd
    obtain ⟨r,hr,hp,hl,hr'⟩ := t.rel d hd
    refine ⟨translatedWord t num r, ⟨r,hr,rfl⟩, ?_⟩
    simpa only [hl, hr', map_one, MonoidHom.comp_apply] using two_entries t num hr hp
  · intro i hi
    rw [original, t.support i hi, map_one]
  · rw [view_test, ite_eq_left rfl, original, t.zero, orig_zero, dest_zero, test, map_bracket]
    rfl
  · intro i hi
    rw [view_test, ite_eq_right hi]

end Lift

/-- Peng, Proposition 6.2 on elements represented by free words. -/
theorem membership (w : FreeGroup X) :
    project (test num w) ∈ Z (W t num) ↔ PresentedGroup.mk rels w = 1 :=
  ⟨sound t num w, complete t num w⟩

end S4Undecidability.Orbit
