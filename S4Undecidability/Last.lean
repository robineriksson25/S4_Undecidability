module

public import S4Undecidability.Attach
public import S4Undecidability.Characters

/-!
# The last attachment in Peng, §4.3

For the last attachment no character on the entire intermediate group
is needed. Both t and D = Vt⁻¹ come from the embedded direct product E₀,
so one can use its projections *after* pulling a relation back along j.
-/

public section

namespace S4Undecidability.Last

open Characters

variable {E H : Type} [Group E] [Group H]
variable (R : FreeGroup Bool) (j : E₀ R →* E) (hj : Function.Injective j)
  (v : K R) (hv : ¬ IsOfFinOrder v)

include hj hv in
/-- Neither a nontrivial power of t nor a nontrivial power of Vt⁻¹ is
in the intersection of the two cyclic groups. -/
theorem independent {n m : ℤ} (eq : j (t R) ^ n = j (base R v * (t R)⁻¹) ^ m) :
    n = 0 ∧ m = 0 := by
  rw [← map_zpow, ← map_zpow] at eq
  have pulled := hj eq
  have h₁ := congrArg (MonoidHom.fst (K R) (Multiplicative ℤ)) pulled
  rw [map_zpow, map_zpow] at h₁
  change (1 : K R) ^ n = (v * 1⁻¹) ^ m at h₁
  rw [one_zpow, inv_one, mul_one] at h₁
  have hm : m = 0 := injective_zpow_iff_not_isOfFinOrder.mpr hv
    (h₁.symm.trans (zpow_zero v).symm)
  rw [hm, zpow_zero] at pulled
  have h₂ := congrArg (MonoidHom.snd (K R) (Multiplicative ℤ)) pulled
  rw [map_zpow, map_one] at h₂
  change Multiplicative.ofAdd (1 : ℤ) ^ n = 1 at h₂
  have hn := congrArg Multiplicative.toAdd h₂
  exact ⟨by simpa using hn, hm⟩

/-- Identify t with the distinguished element of H₀ while forcing the
new factor to centralize the required word D. -/
noncomputable def attach (h : H) (hh : ¬ IsOfFinOrder h) :
    Attach.Step (j (t R)) h (Subgroup.zpowers (j (base R v * (t R)⁻¹))) := by
  refine Attach.attach _ _ _ ?_ ?_ ?_
  · intro c hc
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    exact ((t_commute R _).map j).zpow_right n
  · intro n hn
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hn
    exact (independent R j hj v hv hm.symm).1
  · intro n hn
    exact injective_zpow_iff_not_isOfFinOrder.mpr hh (hn.trans (zpow_zero h).symm)

end S4Undecidability.Last
