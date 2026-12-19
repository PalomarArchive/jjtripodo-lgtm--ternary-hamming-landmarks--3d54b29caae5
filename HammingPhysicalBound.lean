module
public import HammingLowRank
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
open scoped BigOperators

/-- Integer inner products of distinct rows of a scaled projector lie in the
claimed half-open shell. This proof expands sums of squares and does not appeal
to any unformalized Gram factorization. -/
theorem projector_entry_bounds {ι : Type} [Fintype ι] (h N : ℕ) (hN : 0 < N)
    (G : ι → ι → ℤ)
    (hd : ∀ i, G i i = h)
    (hprod : ∀ i j, (∑ k, G i k * G j k) = (N : ℤ) * G i j)
    (hrows : Function.Injective G) :
    ∀ i j, i ≠ j → -(h : ℤ) ≤ G i j ∧ G i j < h := by
  classical
  intro i j hne
  have hi := hprod i i
  have hj := hprod j j
  have hij := hprod i j
  rw [hd i] at hi
  rw [hd j] at hj
  have eplus :
      (∑ k, (G i k + G j k)^2) = 2*(N : ℤ)*((h : ℤ)+G i j) := by
    calc
      _ = ∑ k, (G i k * G i k + G j k * G j k + 2*(G i k * G j k)) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hi, hj, hij]; ring
  have eminus :
      (∑ k, (G i k - G j k)^2) = 2*(N : ℤ)*((h : ℤ)-G i j) := by
    calc
      _ = ∑ k, (G i k * G i k + G j k * G j k - 2*(G i k * G j k)) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hi, hj, hij]; ring
  have ele : 0 ≤ ∑ k, (G i k + G j k)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdif : ∃ k, G i k ≠ G j k := by
    by_contra! hf
    exact hne (hrows (funext hf))
  obtain ⟨k,hk⟩ := hdif
  have hlt : 0 < ∑ k, (G i k - G j k)^2 := by
    have hsub : G i k - G j k ≠ 0 := sub_ne_zero.mpr hk
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hsub)
      (Finset.single_le_sum (fun k _ => sq_nonneg (G i k - G j k))
        (Finset.mem_univ k))
  rw [eplus] at ele
  rw [eminus] at hlt
  have hn : 0 < (2 : ℤ)*(N : ℤ) := by exact_mod_cast (show 0 < 2*N by omega)
  exact ⟨by linarith [(nonneg_of_mul_nonneg_right ele hn)],
    by linarith [(pos_of_mul_pos_right hlt hn.le)]⟩

end TernaryLower
#print axioms TernaryLower.projector_entry_bounds
