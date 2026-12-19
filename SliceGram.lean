module
public import SuffixBalance
public import TernaryBasis
@[expose] public section

namespace Campaign.TriangularHamming
open scoped BigOperators

theorem sum_by_fibers {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (f : R → C) (v : C → ℝ) :
    (∑ r, v (f r)) = ∑ c, (Fintype.card {r // f r = c} : ℝ) * v c := by
  classical
  calc
    (∑ r, v (f r)) = ∑ x : (Σ c, {r // f r = c}), v (f x.2.val) :=
      (Equiv.sum_comp (Equiv.sigmaFiberEquiv f) (fun r => v (f r))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      calc
        (∑ x : {r // f r = c}, v (f x.val)) = ∑ _x : {r // f r = c}, v c := by
          apply Finset.sum_congr rfl
          intro x _
          rw [x.property]
        _ = _ := by simp

theorem slice_basis_cross {l n : ℕ} (g : Phases (l+n)) (a : Vec l)
    (v w : Vec (l+n)) (h : tail v ≠ tail w) (c e : F3) (s t : Fin 2) :
    (∑ r : RowIndex n, basis s (sliceSymbol g a v c r) * basis t (sliceSymbol g a w e r)) = 0 := by
  have hfiber (q : F3 × F3) :
      Fintype.card {r : RowIndex n // (sliceSymbol g a v c r, sliceSymbol g a w e r) = q} = 3^n/3 := by
    rcases q with ⟨x,y⟩
    simpa only [Prod.mk.injEq] using slice_pair_count g a v w h c e x y
  change (∑ r, (fun q : F3 × F3 => basis s q.1 * basis t q.2)
    (sliceSymbol g a v c r, sliceSymbol g a w e r)) = 0
  rw [sum_by_fibers (fun r => (sliceSymbol g a v c r, sliceSymbol g a w e r))
    (fun q => basis s q.1 * basis t q.2)]
  simp_rw [hfiber]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, basis_sum_zero, mul_zero]
  simp

theorem slice_basis_same {l n : ℕ} (g : Phases (l+n)) (a : Vec l)
    (v : Vec (l+n)) (c : F3) (s t : Fin 2) :
    (∑ r : RowIndex n, basis s (sliceSymbol g a v c r) * basis t (sliceSymbol g a v c r))
      = if s = t then (3 * (3:ℝ)^n)/2 else 0 := by
  change (∑ r, (fun q => basis s q * basis t q) (sliceSymbol g a v c r)) = _
  rw [sum_by_fibers (sliceSymbol g a v c) (fun q => basis s q * basis t q)]
  simp_rw [slice_single_count]
  rw [← Finset.mul_sum, basis_gram]
  push_cast
  split_ifs <;> ring

noncomputable def sliceD {l n : ℕ} {J : Type*} (g : Phases (l+n)) (a : Vec l)
    (columns : J → Vec (l+n)) (offset : J → F3) (sign : J → ℝ)
    (r : RowIndex n) (c : J × Fin 2) : ℝ :=
  sign c.1 * basis c.2 (sliceSymbol g a (columns c.1) (offset c.1) r)

theorem slice_gram {l n : ℕ} {J : Type*} [DecidableEq J]
    (g : Phases (l+n)) (a : Vec l) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : J → F3) (sign : J → ℝ) (hsign : ∀ j, sign j ^ 2 = 1)
    (c d : J × Fin 2) :
    (∑ r : RowIndex n, sliceD g a columns offset sign r c * sliceD g a columns offset sign r d)
      = if c = d then (3 * (3:ℝ)^n)/2 else 0 := by
  rcases c with ⟨j,s⟩
  rcases d with ⟨k,t⟩
  by_cases hjk : j = k
  · subst k
    have heq : (∑ r : RowIndex n,
        sliceD g a columns offset sign r (j,s) * sliceD g a columns offset sign r (j,t)) =
      ∑ r : RowIndex n,
        basis s (sliceSymbol g a (columns j) (offset j) r) *
        basis t (sliceSymbol g a (columns j) (offset j) r) := by
      apply Finset.sum_congr rfl
      intro r _
      unfold sliceD
      simp only
      calc
        _ = sign j ^ 2 * (basis s (sliceSymbol g a (columns j) (offset j) r) *
          basis t (sliceSymbol g a (columns j) (offset j) r)) := by ring
        _ = _ := by rw [hsign]; ring
    rw [heq, slice_basis_same]
    simp
  · have hneq : (j,s) ≠ (k,t) := by intro he; exact hjk (congrArg Prod.fst he)
    rw [ite_eq_right hneq]
    have hcross := slice_basis_cross g a (columns j) (columns k) (hinj.ne hjk)
      (offset j) (offset k) s t
    calc
      _ = (sign j * sign k) * ∑ r : RowIndex n,
          basis s (sliceSymbol g a (columns j) (offset j) r) *
          basis t (sliceSymbol g a (columns k) (offset k) r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        unfold sliceD
        simp only
        ring
      _ = 0 := by rw [hcross, mul_zero]

end Campaign.TriangularHamming
