module
public import HammingPolynomial
public import Lower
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
open MvPolynomial
open scoped BigOperators

/-- The geometric interpolation statement in split Gram coordinates. The
off-diagonal set of values is sampled with repetitions allowed. -/
theorem finite_off_diagonal_count {ι : Type} [Fintype ι] (h s : ℕ)
    (a v : ι → Fin h → ℚ) (z : Fin s → ℚ)
    (hd : ∀ i k, (∑ l, a i l * v i l) ≠ z k)
    (ho : ∀ i j, i ≠ j → ∃ k, (∑ l, a i l * v j l) = z k) :
    Fintype.card ι ≤ (h+s).choose s := by
  classical
  let x : ι → Option (Fin h) → ℚ := fun i o => match o with
    | none => 1
    | some k => v i k
  let b : ι → Fin s → MvPolynomial (Option (Fin h)) ℚ := fun i k =>
    C (((∑ l, a i l * v i l) - z k)⁻¹) *
      ((∑ l, C (a i l) * X (some l)) - C (z k) * X none)
  let P : ι → MvPolynomial (Option (Fin h)) ℚ := fun i => ∏ k, b i k
  have hb (i : ι) (k : Fin s) : (b i k).IsHomogeneous 1 := by
    apply IsHomogeneous.C_mul
    exact (IsHomogeneous.sum _ _ _ (fun l _ => isHomogeneous_C_mul_X _ _)).sub
      (isHomogeneous_C_mul_X _ _)
  have hbm (i j : ι) (k : Fin s) :
      eval (x j) (b i k) =
        ((∑ l, a i l * v i l) - z k)⁻¹ * ((∑ l, a i l * v j l) - z k) := by
    simp [b, x]
  apply homogeneous_interpolation_count h s x P
  · intro i
    simpa [P] using
      IsHomogeneous.prod Finset.univ (b i) (fun _ => (1 : ℕ)) (fun k _ => hb i k)
  · intro i j
    by_cases e : i = j
    · subst j
      simp only [P, map_prod, hbm]
      apply Finset.prod_eq_one
      intro k hk
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hd i k))
    · obtain ⟨k, hk⟩ := ho i j e
      simp only [P, map_prod, hbm, if_neg e]
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [hk]

/-- Composes the interpolation count with the already checked integer
arithmetic tail; the remaining physical work is constructing the split Gram
coordinates and their discrete off-diagonal values. -/
theorem logarithmic_tail_of_split_gram {ι : Type} [Fintype ι] (h : ℕ)
    (a v : ι → Fin h → ℚ) (z : Fin ((2*h)/3) → ℚ)
    (hd : ∀ i k, (∑ l, a i l * v i l) ≠ z k)
    (ho : ∀ i j, i ≠ j → ∃ k, (∑ l, a i l * v j l) = z k) :
    (Fintype.card ι)^3 ≤ 2^(5*h) :=
  logarithmic_tail _ _ (finite_off_diagonal_count _ _ a v z hd ho)

end TernaryLower
#print axioms TernaryLower.finite_off_diagonal_count
#print axioms TernaryLower.logarithmic_tail_of_split_gram
