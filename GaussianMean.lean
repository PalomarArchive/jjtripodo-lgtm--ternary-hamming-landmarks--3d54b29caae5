module
public import GramEnergy
public import FiniteMean
@[expose] public section

namespace Campaign.GaussianBudget
open scoped BigOperators
open Campaign.FiniteConcentration

theorem abs_mean_le_mean_abs {R : Type*} [Fintype R] (f : R → ℝ) : |mean f|≤mean (fun r => |f r|) := by
  unfold mean
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤Fintype.card R by positivity)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

noncomputable def gaussianMean {R : Type*} [Fintype R] (b : ℝ) (z : R → ℝ) : ℝ :=
  mean (fun r => gaussian b (z r))
noncomputable def gradient {R C : Type*} [Fintype R] (D : R → C → ℝ) (b : ℝ) (z : R → ℝ) (i : C) : ℝ :=
  transposeD D (fun r => gaussianD b (z r)) i / Fintype.card R

theorem mean_gaussian_taylor {R : Type*} [Fintype R] (b : ℝ) (hb : 0≤b) (z d : R → ℝ) :
    |gaussianMean b (fun r => z r+d r)-gaussianMean b z-mean (fun r => gaussianD b (z r)*d r)|
      ≤ b*mean (fun r => (d r)^2) := by
  have h := abs_mean_le_mean_abs (fun r => gaussian b (z r+d r)-gaussian b (z r)-gaussianD b (z r)*d r)
  have hm := mean_mono _ _ (fun r => by simpa using gaussian_taylor b (z r) (z r+d r) hb)
  rw [mean_const_mul] at hm
  simp only [mean_sub] at h
  exact h.trans hm

theorem mean_linear_gradient {R C : Type*} [Fintype R] [Fintype C]
    (D : R → C → ℝ) (b : ℝ) (z : R → ℝ) (d : C → ℝ) :
    mean (fun r => gaussianD b (z r)*applyD D d r)=∑ i, gradient D b z i*d i := by
  unfold mean
  rw [adjoint_sum]
  simp only [gradient,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The entire squared gradient budget follows from Gram and the actual Gaussian derivative. -/
theorem gaussian_gradient_energy {R C : Type*} [Fintype R] [Nonempty R] [Fintype C] [DecidableEq C]
    (D : R → C → ℝ) (c b : ℝ) (hc : 0≤c) (hb : 0≤b)
    (hgram : ∀ i j, (∑ r, D r i*D r j)=if i=j then c else 0) (z : R → ℝ) :
    (∑ i, (gradient D b z i)^2) ≤ b*c/Fintype.card R := by
  have h := gram_bessel D c hgram hc (fun r => gaussianD b (z r))
  have hs : (∑ r, (gaussianD b (z r))^2) ≤ (Fintype.card R : ℝ)*b := by
    simpa using Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => gaussianD_sq_le b (z r) hb)
  have ht := h.trans (mul_le_mul_of_nonneg_left hs hc)
  have hn := card_pos_real R
  have he : (∑ i, (gradient D b z i)^2)=(∑ i, (transposeD D (fun r => gaussianD b (z r)) i)^2)/(Fintype.card R : ℝ)^2 := by
    simp only [gradient,div_pow,Finset.sum_div]
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  have hh : b*c/(Fintype.card R : ℝ)*(Fintype.card R : ℝ)^2=c*((Fintype.card R : ℝ)*b) := by
    field_simp
  rw [hh]
  exact ht

end Campaign.GaussianBudget
