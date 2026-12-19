module
public import OrthogonalArray
@[expose] public section

namespace Campaign.TriangularHamming

theorem physicalRow_injective {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (hinj : Function.Injective columns)
    (offset : Fin d → F3) (hd : 3^m / 3 < d) :
    Function.Injective (physicalRow g columns offset) := by
  intro r s hrs
  by_cases hu : r.1 = s.1
  · apply Prod.ext hu
    have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
    let j : Fin d := ⟨0, hdpos⟩
    have hj := congrFun hrs j
    simp only [physicalRow, symbol, hu] at hj
    exact add_right_cancel (add_right_cancel hj)
  · let f : Fin d → {v : Vec m // kernel g r.1 v - kernel g s.1 v = s.2-r.2} :=
      fun j => ⟨columns j, by
        have hj := congrFun hrs j
        simp only [physicalRow, symbol] at hj
        linear_combination hj⟩
    have hf : Function.Injective f := by
      intro i j hij
      exact hinj (congrArg Subtype.val hij)
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, row_difference_balanced g r.1 s.1 hu] at hc
    exact (not_le_of_gt hd hc).elim

/-- An actual finite set of distinct physical words, not a multiset of row labels. -/
def physicalCode {m d : ℕ} (g : Phases m) (columns : Fin d → Vec m)
    (offset : Fin d → F3) : Finset (Fin d → F3) :=
  Finset.univ.image (physicalRow g columns offset)

theorem physicalCode_card {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (hinj : Function.Injective columns)
    (offset : Fin d → F3) (hd : 3^m / 3 < d) :
    (physicalCode g columns offset).card = 3 * 3^m := by
  rw [physicalCode, Finset.card_image_of_injective _ (physicalRow_injective g columns hinj offset hd),
    Finset.card_univ, row_index_card]

noncomputable def codeEquiv {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (hinj : Function.Injective columns)
    (offset : Fin d → F3) (hd : 3^m / 3 < d) :
    RowIndex m ≃ {w // w ∈ physicalCode g columns offset} :=
  Equiv.ofBijective (fun r => ⟨physicalRow g columns offset r, by simp [physicalCode]⟩) (by
    constructor
    · intro r s hrs
      exact physicalRow_injective g columns hinj offset hd (congrArg Subtype.val hrs)
    · intro w
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp w.property
      exact ⟨r, Subtype.ext hr⟩)

noncomputable def codePairEquiv {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (hinj : Function.Injective columns)
    (offset : Fin d → F3) (hd : 3^m / 3 < d) (j k : Fin d) (a b : F3) :
    {r : RowIndex m // physicalRow g columns offset r j = a ∧
      physicalRow g columns offset r k = b} ≃
    {w : {w // w ∈ physicalCode g columns offset} // w.val j = a ∧ w.val k = b} :=
  (codeEquiv g columns hinj offset hd).subtypeEquiv (by intro r; rfl)

theorem physicalCode_pair_count {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (hinj : Function.Injective columns)
    (offset : Fin d → F3) (hd : 3^m / 3 < d) (j k : Fin d) (hjk : j ≠ k) (a b : F3) :
    Fintype.card {w : {w // w ∈ physicalCode g columns offset} // w.val j = a ∧ w.val k = b}
      = 3^m / 3 := by
  rw [← Fintype.card_congr (codePairEquiv g columns hinj offset hd j k a b)]
  exact original_label_pair_count g columns hinj offset j k hjk a b

/-- Whole unconditional algebraic result. No randomness, tail bound or discrepancy claim. -/
theorem triangular_simple_OA2 {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (hinj : Function.Injective columns)
    (offset : Fin d → F3) (hd : 3^m / 3 < d) :
    Function.Injective (physicalRow g columns offset) ∧
    (physicalCode g columns offset).card = 3 * 3^m ∧
    (∀ j : Fin d, ∀ a : F3,
      Fintype.card {r : RowIndex m // physicalRow g columns offset r j = a} = 3^m) ∧
    (∀ j k : Fin d, j ≠ k → ∀ a b : F3,
      Fintype.card {w : {w // w ∈ physicalCode g columns offset} //
        w.val j = a ∧ w.val k = b} = 3^m / 3) := by
  exact ⟨physicalRow_injective g columns hinj offset hd,
    physicalCode_card g columns hinj offset hd,
    original_label_single_count g columns offset,
    fun j k hjk a b => physicalCode_pair_count g columns hinj offset hd j k hjk a b⟩

end Campaign.TriangularHamming
