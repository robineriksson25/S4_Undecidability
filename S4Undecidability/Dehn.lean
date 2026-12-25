module

public import S4Undecidability.Gluing

/-!
# Adding meridian relators by Dehn filling

A surjection on the satellite side is enough; the satellite need not be
simply connected. Only the image in the center of the kernel on that side
is killed. We track the comparison on the entire central free presentation.
-/

public section

namespace S4Undecidability.Dehn

open OAI.AlgebraicTopology.VanKampen Subgroup

/-- Descend along a surjection by comparing kernels. -/
theorem descend {A B D : Type} [Group A] [Group B] [Group D]
    (p : A →* B) (hp : Function.Surjective p) (f : A →* D) (hk : p.ker ≤ f.ker) :
    ∃ g : B →* D, ∀ x, g (p x) = f x := by
  let e : A ⧸ p.ker ≃* B := QuotientGroup.liftEquiv _ hp rfl
  let u := QuotientGroup.lift _ f hk
  refine ⟨u.comp e.symm.toMonoidHom, fun x => ?_⟩
  change u (e.symm (e (QuotientGroup.mk' p.ker x))) = f x
  rw [MulEquiv.symm_apply_apply]
  rfl

private theorem kill_conj {G H : Type} [Group G] [Group H] (f : G →* H) {x y : G}
    (h : IsConj x y) (hx : f x = 1) : f y = 1 := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]

variable {I X A : Type} [TopologicalSpace X] (P : StarCover I Unit X)
  (p : FreeGroup A →* P.CenterGroup) (base : Set (FreeGroup A)) (slope : I → FreeGroup A)

/-- One meridian per satellite. The direction of a generator of the kernel
can be chosen to match the slope, and basepoint paths can change it by conjugacy. -/
@[expose] def Meridians : Prop := ∀ i, ∃ c : P.OverlapGroup i P.preferred,
  (P.right i P.preferred).ker = zpowers c ∧ IsConj (p (slope i)) (P.left i P.preferred c)

/-- Given the central presentation and the maps of the overlap groups,
the presentation for the filled space adds precisely the slope words. -/
theorem presentation (surj : Function.Surjective p) (kernel : p.ker = normalClosure base)
    (onto : ∀ i, Function.Surjective (P.right i P.preferred))
    (mer : Meridians P p slope) :
    ∃ e : Loops X P.basepoint ≃* PresentedGroup (base ∪ Set.range slope),
      ∀ w, e (P.fromU (p w)) = PresentedGroup.mk (base ∪ Set.range slope) w := by
  let R := base ∪ Set.range slope
  let q := PresentedGroup.mk R
  have hk : p.ker ≤ q.ker := by
    rw [kernel]
    exact normalClosure_le_normal fun _ h => PresentedGroup.one_of_mem (.inl h)
  obtain ⟨u,hu⟩ := descend p surj q hk
  have sat (i) : ∃ v : P.SideGroup i →* PresentedGroup R,
      ∀ x, v (P.right i P.preferred x) = u (P.left i P.preferred x) := by
    apply descend _ (onto i) (u.comp (P.left i P.preferred))
    obtain ⟨c,hc,he⟩ := mer i
    rw [hc]
    apply zpowers_le.mpr
    change u (P.left i P.preferred c) = 1
    apply kill_conj u he
    rw [hu]
    exact PresentedGroup.one_of_mem (.inr (Set.mem_range_self i))
  choose v hv using sat
  obtain ⟨out,hout⟩ := Gluing.extend P u v (fun i x => (hv i x).symm)
  have kills : normalClosure R ≤ (P.fromU.comp p).ker := by
    apply normalClosure_le_normal
    rintro w (hw | ⟨i,rfl⟩)
    · have h : w ∈ p.ker := kernel.symm ▸ subset_normalClosure hw
      change P.fromU (p w) = 1
      rw [MonoidHom.mem_ker.mp h, map_one]
    · obtain ⟨c,hc,he⟩ := mer i
      have hm : c ∈ (P.right i P.preferred).ker := by rw [hc]; exact mem_zpowers _
      change P.fromU (p (slope i)) = 1
      apply kill_conj P.fromU he.symm
      rw [Gluing.agree, MonoidHom.mem_ker.mp hm, map_one]
  let back : PresentedGroup R →* Loops X P.basepoint :=
    QuotientGroup.lift _ (P.fromU.comp p) kills
  have mul (w) : out (P.fromU (p w)) = q w := (hout _).trans (hu w)
  have l : back.comp out = MonoidHom.id _ := by
    apply Gluing.center_ext P onto
    intro y
    obtain ⟨w,rfl⟩ := surj y
    rw [MonoidHom.comp_apply, mul]
    rfl
  have r : out.comp back = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro y
    obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective R y
    exact mul w
  exact ⟨MonoidHom.toMulEquiv out back l r,mul⟩

end S4Undecidability.Dehn
