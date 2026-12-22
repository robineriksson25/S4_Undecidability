module

public import S4Undecidability.Gluing
public import S4Undecidability.Certificate
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Simple connectivity of the spheres in Peng §2

The complements of the two poles are contractible. Their intersection
is path connected by stereographic projection and the punctured-space
lemma. Apply van Kampen with a single satellite and a single overlap.
-/

public section

namespace S4Undecidability.Spheres

open OAI.AlgebraicTopology.VanKampen Set Metric

theorem two_open_sets {X : Type} [TopologicalSpace X] {U V : Set X}
    (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    (scu : SimplyConnectedSpace U) (scv : SimplyConnectedSpace V)
    (hc : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  obtain ⟨x,hx⟩ := hc.nonempty
  let P : StarCover Unit Unit X :=
    { U := U
      V := fun _ => V
      E := fun _ _ => U ∩ V
      center := ⟨x,hx.1⟩
      sideBasepoint := fun _ => ⟨x,hx.2⟩
      overlapBasepoint := fun _ _ => ⟨x,hx⟩
      overlap_subset_left := fun _ _ => inter_subset_left
      overlap_subset_right := fun _ _ => inter_subset_right
      common := fun hu hv => ⟨(),hu,hv⟩
      cover := fun y => by
        have h : y ∈ U ∪ V := cov.symm ▸ mem_univ y
        exact h.imp_right fun hv => ⟨(),hv⟩
      disjoint_sides := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      disjoint_overlaps := fun _ _ _ h => (h (Subsingleton.elim _ _)).elim
      openU := ou
      openV := fun _ => ov
      openE := fun _ _ => ou.inter ov
      connU := inferInstance
      connV := fun _ => inferInstance
      connE := fun _ _ => isPathConnected_iff_pathConnectedSpace.mp hc
      preferred := ()
      leftPath := fun _ _ => .refl _
      rightPath := fun _ _ => .refl _ }
  have hu : Subsingleton P.CenterGroup := inferInstanceAs (Subsingleton (Loops U ⟨x,hx.1⟩))
  have hv (i) : Subsingleton (P.SideGroup i) :=
    inferInstanceAs (Subsingleton (Loops V ⟨x,hx.2⟩))
  have e : MonoidHom.id (Loops X P.basepoint) = 1 := by
    apply Gluing.center_ext P (fun i y => ⟨1,(hv i).elim _ _⟩)
    intro a
    rw [hu.elim a 1, map_one, map_one, map_one]
  have := P.connected
  apply Certificate.simply_connected P.basepoint
  constructor
  intro a b
  apply (MulEquiv.inv' _).injective
  have trivial (z : Loops X P.basepoint) : z = 1 := DFunLike.congr_fun e z
  exact (trivial _).trans (trivial _).symm

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := ↥(sphere (0 : E (n+1)) 1)

variable {n : ℕ}

noncomputable def chart (v : Sphere n) : ({v}ᶜ : Set (Sphere n)) ≃ₜ E n := by
  let _ : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨by simp [E]⟩
  let c := stereographic' n v
  exact (Homeomorph.setCongr (stereographic'_source (n := n) v).symm).trans
    (c.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := n) v)).trans (Homeomorph.Set.univ _)))

theorem punctured (v : Sphere n) : SimplyConnectedSpace ({v}ᶜ : Set (Sphere n)) :=
  (chart v).toHomotopyEquiv.simplyConnectedSpace

theorem intersection (hn : 2 ≤ n) (u v : Sphere n) (huv : u ≠ v) :
    IsPathConnected (({u}ᶜ ∩ {v}ᶜ) : Set (Sphere n)) := by
  let p : ({u}ᶜ : Set (Sphere n)) := ⟨v,huv.symm⟩
  let e := chart u
  have hr : 1 < Module.rank ℝ (E n) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa [E] using (show 1 < n from hn)
  have path := isPathConnected_compl_singleton_of_one_lt_rank hr (e p)
  let f : E n → Sphere n := fun x => e.symm x
  have he : f '' ({e p}ᶜ) = ({u}ᶜ ∩ {v}ᶜ : Set (Sphere n)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(e.symm x).property, ?_⟩
      intro hy
      have h : e.symm x = p := Subtype.ext hy
      exact hx (e.symm_apply_eq.mp h)
    · rintro ⟨hy,hv⟩
      exact ⟨e ⟨y,hy⟩, fun h => hv (congrArg Subtype.val (e.injective h)),
        congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)⟩
  rw [← he]
  exact path.image (continuous_subtypeVal.comp e.symm.continuous)

theorem simply_connected (hn : 2 ≤ n) : SimplyConnectedSpace (Sphere n) := by
  let v : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  apply two_open_sets isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
    _ (punctured v) (punctured (-v)) (intersection hn v (-v) h)
  ext x
  by_cases hx : x = v
  · simp [hx,h]
  · simp [hx]

theorem two : SimplyConnectedSpace (Sphere 2) := simply_connected (by decide)
theorem three : SimplyConnectedSpace (Sphere 3) := simply_connected (by decide)
theorem four : SimplyConnectedSpace Certificate.Sphere4 := simply_connected (n := 4) (by decide)

end S4Undecidability.Spheres
