module
public import GaussianTaylor
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

namespace Campaign.GaussianBudget
open scoped BigOperators

noncomputable def applyD {R C : Type*} [Fintype C] (D : R → C → ℝ) (x : C → ℝ) (r : R) : ℝ :=
  ∑ i, D r i*x i
noncomputable def transposeD {R C : Type*} [Fintype R] (D : R → C → ℝ) (u : R → ℝ) (i : C) : ℝ :=
  ∑ r, D r i*u r

theorem adjoint_sum {R C : Type*} [Fintype R] [Fintype C]
    (D : R → C → ℝ) (x : C → ℝ) (u : R → ℝ) :
    (∑ r, u r*applyD D x r) = ∑ i, transposeD D u i*x i := by
  simp only [applyD,transposeD,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem gram_transpose_apply {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (D : R → C → ℝ) (c : ℝ)
    (hgram : ∀ i j, (∑ r, D r i*D r j)=if i=j then c else 0)
    (x : C → ℝ) (i : C) : transposeD D (applyD D x) i=c*x i := by
  simp only [transposeD,applyD,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j : C) : (∑ r, D r i*(D r j*x j))=(if i=j then c else 0)*x j := by
    rw [← hgram,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp_rw [he]
  simp

theorem gram_energy {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (D : R → C → ℝ) (c : ℝ)
    (hgram : ∀ i j, (∑ r, D r i*D r j)=if i=j then c else 0)
    (x : C → ℝ) : (∑ r, (applyD D x r)^2)=c*∑ i, (x i)^2 := by
  simp only [pow_two]
  rw [adjoint_sum D x (applyD D x)]
  simp_rw [gram_transpose_apply D c hgram]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Bessel's inequality is derived from the actual finite Gram identity. -/
theorem gram_bessel {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (D : R → C → ℝ) (c : ℝ)
    (hgram : ∀ i j, (∑ r, D r i*D r j)=if i=j then c else 0)
    (hc : 0≤c) (u : R → ℝ) : (∑ i, (transposeD D u i)^2) ≤ c*∑ r, (u r)^2 := by
  let q := transposeD D u
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (applyD D q)
  rw [adjoint_sum D q u,gram_energy D c hgram q] at hs
  have he : (∑ i, transposeD D u i*q i)=∑ i, (q i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [q]
    ring
  rw [he] at hs
  have hn : 0≤∑ i, (q i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hr : 0≤c*∑ r, (u r)^2 := mul_nonneg hc (Finset.sum_nonneg (fun r _ => sq_nonneg _))
  change (∑ i, (q i)^2)≤c*∑ r, (u r)^2
  nlinarith

end Campaign.GaussianBudget
