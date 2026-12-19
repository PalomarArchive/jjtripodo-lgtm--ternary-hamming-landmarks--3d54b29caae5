module
public import ScaleConstants
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.OccupancyProbability
attribute [local instance] Classical.propDecidable

abbrev Support (d r : ℕ) := {s : Finset (Fin d) // s.card=r}
abbrev Pattern (d r : ℕ) := (s : Support d r) × ({j : Fin d // j∈s.1} → Bool × F3)

theorem support_card (d r : ℕ) : Fintype.card (Support d r)=d.choose r := by
  classical
  have he : (Support d r) ≃ ↥((Finset.univ : Finset (Fin d)).powersetCard r) :=
    Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
  rw [Fintype.card_congr he,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem pattern_card (d r : ℕ) : Fintype.card (Pattern d r)=d.choose r*6^r := by
  classical
  rw [Fintype.card_sigma]
  have he (s : Support d r) : Fintype.card ({j : Fin d // j∈s.1} → Bool × F3)=6^r := by
    simp [Fintype.card_prod,ZMod.card,s.2]
  simp_rw [he]
  simp

theorem choose_factorial_bound (d r : ℕ) : (d.choose r:ℝ)≤(d:ℝ)^r/(r.factorial:ℝ) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<r.factorial)).mpr
  have hd := Nat.descFactorial_le_pow d r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hc : (r.factorial:ℝ)*d.choose r≤(d:ℝ)^r := by exact_mod_cast hd
  nlinarith

theorem pattern_entropy_base {d r M : ℕ} (hr : 0<r) (hd : d≤M) :
    (Fintype.card (Pattern d r):ℝ)≤(18*(M:ℝ)/r)^r := by
  rw [pattern_card,Nat.cast_mul,Nat.cast_pow]
  have hc := choose_factorial_bound d r
  have hf := inverse_factorial_bound r hr
  calc
    (d.choose r:ℝ)*(6:ℝ)^r ≤ ((d:ℝ)^r/(r.factorial:ℝ))*(6:ℝ)^r := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((d:ℝ)^r*(1/(r.factorial:ℝ)))*(6:ℝ)^r := by ring
    _ ≤ ((d:ℝ)^r*(3/(r:ℝ))^r)*(6:ℝ)^r := by gcongr
    _ = (18*(d:ℝ)/r)^r := by rw [←mul_pow,←mul_pow]; congr 1; ring
    _ ≤ (18*(M:ℝ)/r)^r := by gcongr

end Campaign.GlobalHamming
