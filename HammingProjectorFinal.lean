module
public import HammingProjectorAlgebra
public import HammingOA2Moments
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
open scoped Matrix
open Finset

private def projectorA {d : ℕ} (S : Finset (TernaryWord d)) : Matrix ↥S (ContrastIndex d) ℚ :=
  fun w q => contrastValue w.1 q

private def projectorB {d : ℕ} (S : Finset (TernaryWord d)) : Matrix (ContrastIndex d) ↥S ℚ :=
  fun q w => basisWeight q * contrastValue w.1 q

private theorem moment_matrix {d : ℕ} (S : Finset (TernaryWord d)) (hd : 2 ≤ d)
    (hs : Saturated S) :
    projectorB S * projectorA S = (S.card : ℚ) • (1 : Matrix (ContrastIndex d) (ContrastIndex d) ℚ) := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ w : ↥S, (basisWeight i * contrastValue w.1 i) * contrastValue w.1 j) =
    (S.card : ℚ) * (1 : Matrix (ContrastIndex d) (ContrastIndex d) ℚ) i j
  rw [OA2_contrast_moment S hd hs]
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

private theorem ordinary_distance_sum {d : ℕ} (x y : TernaryWord d) :
    ∑ j : Fin d, (if x j = y j then 2 else -1 : ℚ) =
       2*(d : ℚ)-3*(hammingDist x y : ℚ) := by
  classical
  have e (j : Fin d) : (if x j = y j then 2 else -1 : ℚ) =
      2-3*(if x j ≠ y j then 1 else 0 : ℚ) := by
    by_cases h : x j = y j <;> norm_num [h]
  simp_rw [e]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hammingDist]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

private theorem correction_matrix {d : ℕ} (S : Finset (TernaryWord d)) (w z : ↥S) :
    (projectorA S * projectorB S) w z = (2*(d : ℚ)+1)-3*(hammingDist w.1 z.1 : ℚ) := by
  rw [Matrix.mul_apply]
  unfold projectorA projectorB
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [basisWeight, contrastValue, mul_one]
  simp_rw [← mul_assoc, mul_comm (contrast _ _) (contrastWeight _), contrast_kernel]
  rw [ordinary_distance_sum]
  ring

/-- The concrete rational complementary projector identities for an actual
ordinary ternary saturated landmark set. -/
theorem landmark_projector_identities {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (TernaryWord d)) (hn : S.Nonempty) (hs : Saturated S) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i j =>
      (landmarkGram S i j : ℚ)))) ≤ S.card-(2*d+1) ∧
    (∀ i j : ↥S, (∑ k, landmarkGram S i k * landmarkGram S j k) =
      (S.card : ℤ) * landmarkGram S i j) := by
  classical
  let G : Matrix ↥S ↥S ℚ := (S.card : ℚ) • 1 - projectorA S*projectorB S
  have hnq : (S.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hn)
  have e (i j : ↥S) : G i j = (landmarkGram S i j : ℚ) := by
    change (S.card : ℚ) * (1 : Matrix ↥S ↥S ℚ) i j - (projectorA S * projectorB S) i j = _
    rw [correction_matrix]
    unfold landmarkGram
    push_cast
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  obtain ⟨prod,rank⟩ := split_projector (S.card : ℚ) hnq (projectorA S) (projectorB S) (moment_matrix S hd hs)
  change G*G = (S.card : ℚ) • G at prod
  change G.rank ≤ _ at rank
  constructor
  · have he : (fun i j => (landmarkGram S i j : ℚ)) = G.row := by
      funext i j; exact (e i j).symm
    rw [he, ← Matrix.rank_eq_finrank_span_row]
    simpa [Nat.mul_comm, Nat.add_comm] using rank
  · intro i j
    have eq := congrArg (fun X : Matrix ↥S ↥S ℚ => X i j) prod
    have hG {i j : ↥S} : G i j = G j i := by
      rw [e,e]
      unfold landmarkGram
      rw [hammingDist_comm]
      by_cases hh : i = j
      · subst j; rfl
      · simp [hh, Ne.symm hh]
    change (G*G) i j = (S.card : ℚ)*G i j at eq
    rw [Matrix.mul_apply] at eq
    have eq' : (∑ k, G i k * G j k) = (S.card : ℚ)*G i j := by
      calc
        _ = ∑ k, G i k * G k j := Finset.sum_congr rfl (fun k _ => by rw [hG (i := j) (j := k)])
        _ = _ := eq
    simp_rw [e] at eq'
    exact_mod_cast eq'

/-- The manuscript's integer form of the unconditional logarithmic excess
bound for ordinary saturated ternary Hamming landmark sets. -/
theorem logarithmic_excess {d : ℕ} (hd : 2 ≤ d) (S : Finset (TernaryWord d))
    (hn : S.Nonempty) (hs : Saturated S) :
    S.card^3 ≤ 2^(5*(S.card-(2*d+1))) := by
  obtain ⟨hr, hp⟩ := landmark_projector_identities hd S hn hs
  exact logarithmic_excess_from_projector hd S hn hs hr hp

end TernaryLower
#print axioms TernaryLower.landmark_projector_identities
#print axioms TernaryLower.logarithmic_excess
