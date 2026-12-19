module
public import HammingAnnihilator
public import Mathlib.LinearAlgebra.Dimension.Free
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

/-- A rational matrix with a diagonal separated from an s-point alphabet of
off-diagonal entries and row-span dimension at most h has at most (h+s choose s)
rows. The row rank is used directly; a positive Gram decomposition is unnecessary. -/
theorem rational_low_rank_alphabet_count {ι : Type} [Fintype ι] (h s : ℕ)
    (G : ι → ι → ℚ) (z : Fin s → ℚ)
    (hr : Module.finrank ℚ (Submodule.span ℚ (Set.range G)) ≤ h)
    (hd : ∀ i k, G i i ≠ z k)
    (ho : ∀ i j, i ≠ j → ∃ k, G i j = z k) :
    Fintype.card ι ≤ (h+s).choose s := by
  classical
  let V := Submodule.span ℚ (Set.range G)
  let r := Module.finrank ℚ V
  let b := Module.finBasis ℚ V
  let row : ι → V := fun i => ⟨G i, Submodule.subset_span (Set.mem_range_self i)⟩
  let a : ι → Fin r → ℚ := fun i k => b.repr (row i) k
  let v : ι → Fin r → ℚ := fun j k => (b k : ι → ℚ) j
  have fact (i j : ι) : (∑ k, a i k * v j k) = G i j := by
    have hp := congrArg (fun z : V => (z : ι → ℚ) j) (b.sum_repr (row i))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, a, v, row] using hp
  refine (finite_off_diagonal_count r s a v z ?_ ?_).trans
    (Nat.choose_le_choose _ (Nat.add_le_add_right hr _))
  · intro i k
    rw [fact]
    exact hd i k
  · intro i j hne
    simpa only [fact] using ho i j hne

end TernaryLower
#print axioms TernaryLower.rational_low_rank_alphabet_count

namespace TernaryLower
open scoped BigOperators

/-- The fixed-radius arithmetic corollary of the low-rank alphabet theorem.
There is no separate count premise. -/
theorem integer_projector_log_bound {ι : Type} [Fintype ι] (h : ℕ)
    (G : ι → ι → ℤ)
    (hr : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i j => (G i j : ℚ)))) ≤ h)
    (hd : ∀ i, G i i = h)
    (hb : ∀ i j, i ≠ j → -(h : ℤ) ≤ G i j ∧ G i j < h)
    (hm : ∀ i j, i ≠ j → (3 : ℤ) ∣ (h : ℤ) - G i j) :
    (Fintype.card ι)^3 ≤ 2^(5*h) := by
  let z : Fin ((2*h)/3) → ℚ := fun k => (h : ℚ) - 3 * ((k.val : ℚ) + 1)
  apply logarithmic_tail _ _
  apply rational_low_rank_alphabet_count h _ (fun i j => (G i j : ℚ)) z hr
  · intro i k eq
    simp only [hd, z, Int.cast_natCast] at eq
    have hp : (0 : ℚ) ≤ k.val := Nat.cast_nonneg _
    linarith
  · intro i j hij
    obtain ⟨hl, hu⟩ := hb i j hij
    obtain ⟨k, hk⟩ := hm i j hij
    have h1 : 1 ≤ k := by omega
    have h2 : 3 * k ≤ 2 * (h : ℤ) := by omega
    let n := (k-1).toNat
    have hn : (n : ℤ) = k-1 := Int.toNat_of_nonneg (by omega)
    have hlt : n < (2*h)/3 := by omega
    refine ⟨⟨n,hlt⟩, ?_⟩
    have hf : G i j = (h : ℤ) - 3 * ((n : ℤ) + 1) := by omega
    dsimp [z]
    exact_mod_cast hf

end TernaryLower
#print axioms TernaryLower.integer_projector_log_bound
