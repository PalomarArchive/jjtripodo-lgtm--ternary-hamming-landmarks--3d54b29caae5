module
public import SliceGram
public import Mathlib.Data.Matrix.Mul
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Campaign.TriangularHamming
open scoped BigOperators

def head {l n : ℕ} (u : Vec (l+n)) : Vec l := fun i => u (Fin.castAdd n i)

@[simp] theorem head_append {l n} (a : Vec l) (b : Vec n) : head (Fin.append a b) = a := by
  funext i; exact Fin.append_left a b i

@[simp] theorem tail_append {l n} (a : Vec l) (b : Vec n) : tail (Fin.append a b) = b := by
  funext i; exact Fin.append_right a b i

theorem append_head_tail {l n} (u : Vec (l+n)) : Fin.append (head u) (tail u) = u := by
  exact Fin.append_castAdd_natAdd

def rowAppendEquiv (l n : ℕ) : Vec l × RowIndex n ≃ RowIndex (l+n) where
  toFun r := (Fin.append r.1 r.2.1, r.2.2)
  invFun r := (head r.1, (tail r.1,r.2))
  left_inv r := by rcases r with ⟨a,b,z⟩; simp
  right_inv r := by rcases r with ⟨u,z⟩; simp only [append_head_tail]

noncomputable def blockD {l n : ℕ} {J : Type*} (g : Phases (l+n))
    (columns : J → Vec (l+n)) (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (r : RowIndex (l+n)) (c : Vec l × (J × Fin 2)) : ℝ :=
  if head r.1 = c.1 then
    sliceD g c.1 columns (offset c.1) (sign c.1) (tail r.1,r.2) c.2 else 0

/-- The reconstructed suffix formula is exactly the original full kernel on its active prefix. -/
theorem blockD_actual {l n : ℕ} {J : Type*} (g : Phases (l+n))
    (columns : J → Vec (l+n)) (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (r : RowIndex (l+n)) (c : Vec l × (J × Fin 2)) :
    blockD g columns offset sign r c = if head r.1 = c.1 then
      sign c.1 c.2.1 * basis c.2.2 (r.2 + offset c.1 c.2.1 + kernel g r.1 (columns c.2.1)) else 0 := by
  unfold blockD sliceD sliceSymbol
  split_ifs with h
  · rw [← h, append_head_tail]
  · rfl

@[simp] theorem blockD_append {l n : ℕ} {J : Type*} (g : Phases (l+n))
    (columns : J → Vec (l+n)) (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (a : Vec l) (r : RowIndex n) (c : Vec l × (J × Fin 2)) :
    blockD g columns offset sign (rowAppendEquiv l n (a,r)) c =
      if a = c.1 then sliceD g c.1 columns (offset c.1) (sign c.1) r c.2 else 0 := by
  simp [rowAppendEquiv, blockD]

theorem block_gram {l n : ℕ} {J : Type*} [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (hsign : ∀ a j, sign a j ^ 2 = 1) (c d : Vec l × (J × Fin 2)) :
    (∑ r : RowIndex (l+n), blockD g columns offset sign r c * blockD g columns offset sign r d)
      = if c = d then (3 * (3:ℝ)^n)/2 else 0 := by
  rw [← Equiv.sum_comp (rowAppendEquiv l n), Fintype.sum_prod_type]
  simp only [blockD_append]
  rcases c with ⟨a,c⟩
  rcases d with ⟨b,d⟩
  simp only
  by_cases hab : a = b
  · subst b
    have heq (x : Vec l) :
        (∑ r : RowIndex n,
          (if x = a then sliceD g a columns (offset a) (sign a) r c else 0) *
          (if x = a then sliceD g a columns (offset a) (sign a) r d else 0)) =
        if x = a then ∑ r : RowIndex n,
          sliceD g a columns (offset a) (sign a) r c * sliceD g a columns (offset a) (sign a) r d
        else 0 := by
      by_cases h : x = a <;> simp [h]
    simp_rw [heq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [slice_gram g a columns hinj (offset a) (sign a) (hsign a)]
    simp
  · have hneq : (a,c) ≠ (b,d) := by intro h; exact hab (congrArg Prod.fst h)
    rw [if_neg hneq]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro r _
    by_cases hxa : x = a
    · simp [hxa,hab]
    · simp [hxa]

/-- Full conditioned-prefix matrix identity, with actual original physical rows. -/
theorem block_matrix_gram {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (hsign : ∀ a j, sign a j ^ 2 = 1) :
    let D : Matrix (RowIndex (l+n)) (Vec l × (J × Fin 2)) ℝ := blockD g columns offset sign
    Matrix.transpose D * D =
      ((3 * (3:ℝ)^n)/2) • (1 : Matrix (Vec l × (J × Fin 2)) (Vec l × (J × Fin 2)) ℝ) := by
  dsimp only
  ext c d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [block_gram g columns hinj offset sign hsign]
  split_ifs <;> ring

end Campaign.TriangularHamming
