module
public import GaussianLattice
public import AtomControls
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.PhaseTail
open scoped BigOperators
open Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.TernaryAtom Campaign.TriangularHamming

theorem mean_finset_sum {A I : Type*} [Fintype A] (S : Finset I) (f : I → A → ℝ) :
    mean (fun a => ∑ i ∈ S, f i a)=∑ i ∈ S, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm,Finset.sum_div]

/-- Grouping the actual finite samples by their integer values pays the expectation bound. -/
theorem integer_gaussian_expectation {A : Type*} [Fintype A] (X : A → ℤ)
    (b p : ℝ) (hb : 0<b) (hp : 0≤p)
    (hatom : ∀ k : ℤ, mean (fun a => if X a=k then (1:ℝ) else 0)≤p) :
    mean (fun a => gaussian b (X a : ℝ))≤p*(1+Real.sqrt (Real.pi/b)) := by
  classical
  let S := Finset.univ.image X
  have he (a : A) : gaussian b (X a : ℝ)=
      ∑ k ∈ S, (if X a=k then (1:ℝ) else 0)*gaussian b (k:ℝ) := by
    simp [S,ite_mul,Finset.mem_image]
  rw [mean_congr _ _ he,mean_finset_sum]
  simp_rw [mean_mul_const]
  calc
    (∑ k ∈ S, mean (fun a => if X a=k then (1:ℝ) else 0)*gaussian b (k:ℝ)) ≤
        ∑ k ∈ S, p*gaussian b (k:ℝ) :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hatom k) (Real.exp_pos _).le)
    _ = p*(∑ k ∈ S, gaussian b (k:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ p*(1+Real.sqrt (Real.pi/b)) := mul_le_mul_of_nonneg_left (gaussian_finite_lattice b hb S) hp

/-- Actual arbitrary-offset/sign ternary samples, not an assumed small-ball distribution. -/
theorem ternary_gaussian_expectation (n : ℕ) (hn : 0<n)
    (negative : Fin n → Bool) (offset : Fin n → F3) (T : ℤ) (b : ℝ) (hb : 0<b) :
    mean (fun w : Cube F3 n => gaussian b
      ((T+∑ i, (if negative i then (-1:ℤ) else 1)*intStep (offset i+w i) : ℤ) : ℝ)) ≤
      (1/Real.sqrt (n:ℝ))*(1+Real.sqrt (Real.pi/b)) := by
  apply integer_gaussian_expectation _ b (1/Real.sqrt (n:ℝ)) hb (by positivity)
  intro k
  have h := literal_signed_shift_atom n negative offset (k-T)
  have he (w : Cube F3 n) :
      (if T+(∑ i, (if negative i then (-1:ℤ) else 1)*intStep (offset i+w i))=k then (1:ℝ) else 0)=
      if (∑ i, (if negative i then (-1:ℤ) else 1)*intStep (offset i+w i))=k-T then 1 else 0 := by
    congr 1
    apply propext
    omega
  rw [mean_congr _ _ he]
  apply h.trans
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    (Real.sqrt_le_sqrt (by linarith : (n:ℝ)≤(n:ℝ)+1))

theorem gaussian_expectation_factor (s : ℝ) (hs : 400≤s) :
    (1/Real.sqrt s)*(1+Real.sqrt (Real.pi/(100/s)))≤1/4 := by
  have hs0 : 0<s := by linarith
  have hr : 20≤Real.sqrt s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hscale : Real.sqrt (Real.pi/(100/s))≤Real.sqrt s/5 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,Real.sq_sqrt hs0.le]
    have he : Real.pi/(100/s)=Real.pi*s/100 := by field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hs0.le]
  have h1 := mul_le_mul_of_nonneg_left hscale (by positivity : 0≤1/Real.sqrt s)
  have he : (1/Real.sqrt s)*(1+Real.sqrt s/5)=1/Real.sqrt s+1/5 := by
    have hz : Real.sqrt s≠0 := ne_of_gt (Real.sqrt_pos.mpr hs0)
    field_simp
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<20) hr
  nlinarith

/-- Genuine expectation <=1/4, derived from actual atoms and the proved Gaussian lattice bound. -/
theorem large_ternary_gaussian_expectation (n : ℕ) (hn : 400≤n)
    (negative : Fin n → Bool) (offset : Fin n → F3) (T : ℤ) :
    mean (fun w : Cube F3 n => gaussian (100/(n:ℝ))
      ((T+∑ i, (if negative i then (-1:ℤ) else 1)*intStep (offset i+w i) : ℤ) : ℝ))≤1/4 := by
  have hn0 : 0<n := by omega
  exact (ternary_gaussian_expectation n hn0 negative offset T (100/(n:ℝ)) (by positivity)).trans
    (gaussian_expectation_factor n (by exact_mod_cast hn))

end Campaign.PhaseTail
