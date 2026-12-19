module
public import Mathlib.Analysis.Real.Sqrt
public import MatchingEncoding
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.InjectionMatching
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The actual uniform fraction of matching-valid injections, not a product law. -/
noncomputable def matchingMass {S G : Type*} [Fintype S] {q h : ℕ}
    (group : S → G) (anchor : Fin h → Fin q) : ℝ :=
  (Fintype.card {e : (Fin q ⊕ Fin h) ↪ S // SameGroups group anchor e}:ℝ)/
    Fintype.card ((Fin q ⊕ Fin h) ↪ S)

theorem descending_split (M q h : ℕ) :
    M.descFactorial (q+h)=M.descFactorial q*(M-q).descFactorial h := by
  have ht := Nat.descFactorial_mul_descFactorial (n:=M) (k:=q) (m:=q+h) (by omega)
  simpa [Nat.add_sub_cancel_left,mul_comm] using ht.symm

theorem descending_completion_lower (M q h : ℕ) (hr : q+h≤M) :
    (M-(q+h)+1)^h≤(M-q).descFactorial h := by
  have ht := Nat.pow_sub_le_descFactorial (M-q) h
  have he : M-q+1-h=M-(q+h)+1 := by omega
  rwa [he] at ht

/-- Exact without-replacement fixed-matching bound. All q+h labels are sampled
by ONE uniform injection. Even coincident anchor groups cause no extra premise. -/
theorem matching_mass_le {S G : Type*} [Fintype S] {q h A : ℕ}
    (group : S → G) (anchor : Fin h → Fin q)
    (hfiber : ∀ g, Fintype.card {x : S // group x=g}≤A)
    (hr : q+h≤Fintype.card S) :
    matchingMass group anchor≤((A:ℝ)/(Fintype.card S-(q+h)+1:ℕ))^h := by
  let M := Fintype.card S
  have hq : q≤M := by dsimp [M]; omega
  have hD : (0:ℝ)<M.descFactorial q := by exact_mod_cast (Nat.descFactorial_pos.mpr hq)
  have hE : (0:ℝ)<(M-q).descFactorial h := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show h≤M-q by dsimp [M]; omega))
  have hK : (0:ℝ)<(M-(q+h)+1:ℕ) := by positivity
  have hcount : (Fintype.card {e : (Fin q ⊕ Fin h) ↪ S // SameGroups group anchor e}:ℝ)≤
      (M.descFactorial q:ℝ)*(A:ℝ)^h := by exact_mod_cast matching_count group anchor hfiber
  have hlower : ((M-(q+h)+1:ℕ):ℝ)^h≤((M-q).descFactorial h:ℝ) := by
    exact_mod_cast descending_completion_lower M q h hr
  unfold matchingMass
  rw [Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  change _/(M.descFactorial (q+h):ℝ)≤_
  rw [descending_split,Nat.cast_mul]
  calc
    _ ≤ ((M.descFactorial q:ℝ)*(A:ℝ)^h)/((M.descFactorial q:ℝ)*((M-q).descFactorial h:ℝ)) :=
      div_le_div_of_nonneg_right hcount (mul_pos hD hE).le
    _ = (A:ℝ)^h/((M-q).descFactorial h:ℝ) := by field_simp
    _ ≤ (A:ℝ)^h/((M-(q+h)+1:ℕ):ℝ)^h :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hK h) hlower
    _ = ((A:ℝ)/(Fintype.card S-(q+h)+1:ℕ))^h := by rw [div_pow]

end Campaign.InjectionMatching
