module
public import Triangular
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace Campaign.TriangularHamming
open scoped BigOperators

/-- Exact cosine values at the three ternary phases. -/
noncomputable def cos3 (x : F3) : ℝ := if x = 0 then 1 else -1/2

/-- Exact sine values at the three ternary phases. -/
noncomputable def sin3 (x : F3) : ℝ := if x = 0 then 0 else if x = 1 then Real.sqrt 3/2 else -Real.sqrt 3/2

/-- Literal ordinary-Hamming distance increment table. -/
def increment (x : F3) : ℝ := if x = 0 then 0 else if x = 1 then 1 else -1

noncomputable def basis (t : Fin 2) (x : F3) : ℝ := if t = 0 then cos3 x else sin3 x

noncomputable def phaseVector (h : F3) (t : Fin 2) : ℝ :=
  if t = 0 then (2/Real.sqrt 3)*sin3 h else (2/Real.sqrt 3)*cos3 h

theorem sqrt_three_sq : (Real.sqrt 3)^2 = 3 := by norm_num

theorem sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 := by positivity

theorem f3_cases (x : F3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem ternary_addition (x h : F3) :
    increment (x+h) = ∑ t : Fin 2, basis t x * phaseVector h t := by
  have hs := sqrt_three_sq
  have hn := sqrt_three_ne_zero
  simp only [Fin.sum_univ_two, basis, phaseVector]
  norm_num
  rcases f3_cases x with rfl | rfl | rfl <;>
    rcases f3_cases h with rfl | rfl | rfl <;>
    simp +decide [increment, cos3, sin3] <;>
    field_simp <;> nlinarith

theorem sum_three (f : F3 → ℝ) : ∑ x : F3, f x = f 0 + f 1 + f 2 := by
  exact Fin.sum_univ_three (fun x : Fin 3 => f x)

theorem basis_sum_zero (t : Fin 2) : ∑ x : F3, basis t x = 0 := by
  rw [sum_three]
  fin_cases t <;> simp +decide [basis, cos3, sin3] <;> ring

theorem basis_gram (s t : Fin 2) :
    (∑ x : F3, basis s x * basis t x) = if s = t then 3/2 else 0 := by
  have hs := sqrt_three_sq
  rw [sum_three]
  fin_cases s <;> fin_cases t <;>
    simp +decide [basis, cos3, sin3] <;> norm_num <;> nlinarith

end Campaign.TriangularHamming
