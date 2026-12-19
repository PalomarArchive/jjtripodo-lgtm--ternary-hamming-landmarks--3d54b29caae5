module
public import HierarchyPhase
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Campaign.TriangularHamming
open scoped BigOperators

def letterDistance (x a : F3) : ℝ := if x = a then 0 else 1

def endpointSign (a b : F3) : ℝ := if b = a+1 then -1 else 1

theorem endpointSign_sq (a b : F3) : endpointSign a b ^ 2 = 1 := by
  unfold endpointSign; split_ifs <;> norm_num

/-- All six unequal ordered endpoint-letter choices, with no omitted orientation. -/
theorem literal_endpoint_increment (a b x : F3) (hab : a ≠ b) :
    letterDistance x a - letterDistance x b = endpointSign a b * increment (x+(a+b)) := by
  rcases f3_cases a with rfl | rfl | rfl <;>
    rcases f3_cases b with rfl | rfl | rfl <;>
    rcases f3_cases x with rfl | rfl | rfl <;>
    simp_all +decide [letterDistance, endpointSign, increment]

/-- Distinct allowed phase vectors have exactly squared Euclidean distance four. -/
theorem phase_distance_sq (h k : F3) (hne : h ≠ k) :
    (∑ t : Fin 2, (phaseVector h t - phaseVector k t)^2) = 4 := by
  have hs := sqrt_three_sq
  have hn := sqrt_three_ne_zero
  simp only [Fin.sum_univ_two, phaseVector]
  norm_num
  rcases f3_cases h with rfl | rfl | rfl <;>
    rcases f3_cases k with rfl | rfl | rfl <;>
    simp_all +decide [sin3, cos3] <;> field_simp <;> nlinarith [sqrt_three_sq]

/-- Whole deterministic conditional interface: actual hierarchy representation AND its derived Gram. -/
theorem conditional_hierarchy_interface {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (hl : 0 < l) (hn : 0 < n) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (hsign : ∀ a j, sign a j ^ 2 = 1)
    (h : Prefix (l+n) (splitCut l n hn) → Suffix (l+n) (splitCut l n hn) → F3) :
    let D : Matrix (RowIndex (l+n)) (Vec l × (J × Fin 2)) ℝ :=
      blockD (replaceLevel g (splitCut l n hn) (fun _ _ => 0)) columns offset sign
    Matrix.transpose D * D = ((3 * (3:ℝ)^n)/2) • 1 ∧
    (∀ r : RowIndex (l+n),
      (∑ c, D r c * hierarchyVector hn columns h c) =
        ∑ j, sign (head r.1) j * increment (r.2+offset (head r.1) j+
          kernel (replaceLevel g (splitCut l n hn) h) r.1 (columns j))) ∧
    Fintype.card (RowIndex (l+n)) = 3 * 3^l * 3^n ∧
    Fintype.card (Vec l × (J × Fin 2)) = 2 * 3^l * Fintype.card J := by
  dsimp only
  refine ⟨block_matrix_gram _ columns hinj offset sign hsign,
    hierarchy_matrix_representation hl hn g columns offset sign h, ?_, ?_⟩
  · rw [row_index_card, pow_add]; ring
  · simp [Vec, Fintype.card_pi, ZMod.card]
    ring

end Campaign.TriangularHamming
