module
public import HammingProjectorFinal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace TernaryLower

/-- Exact real form of the manuscript's lower bound, with log₂ written as
log(x)/log(2). -/
theorem logarithmic_excess_real {d : ℕ} (hd : 2 ≤ d) (S : Finset (TernaryWord d))
    (hn : S.Nonempty) (hs : Saturated S) :
    (2*d+1 : ℕ) + (3/5 : ℝ) * (Real.log S.card / Real.log 2) ≤ (S.card : ℝ) := by
  have h := logarithmic_excess hd S hn hs
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hn)
  have H : (S.card : ℝ)^3 ≤ (2 : ℝ)^(5*(S.card-(2*d+1))) := by exact_mod_cast h
  have he := Real.log_le_log (pow_pos hp _) H
  rw [Real.log_pow, Real.log_pow] at he
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrao := rao S hn hs
  have hcast : ((S.card-(2*d+1) : ℕ) : ℝ) = (S.card : ℝ) - (2*d+1 : ℕ) :=
    Nat.cast_sub hrao
  simp only [Nat.cast_mul, Nat.cast_ofNat, hcast] at he
  have ht : (3 : ℝ) * (Real.log S.card / Real.log 2) ≤
      5*((S.card : ℝ) - (2*d+1 : ℕ)) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hl).2
    linarith
  linarith

end TernaryLower
#print axioms TernaryLower.logarithmic_excess_real
