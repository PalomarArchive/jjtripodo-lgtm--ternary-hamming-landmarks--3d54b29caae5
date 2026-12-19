module
public import GaussianControls
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Campaign.PhaseTail
open scoped BigOperators
open MeasureTheory Set Campaign.GaussianBudget

theorem gaussian_antitone_nonneg (b : ℝ) (hb : 0≤b) : AntitoneOn (gaussian b) (Ici 0) := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  have hs : x^2≤y^2 := sq_le_sq₀ hx hy |>.mpr hxy
  nlinarith

theorem gaussian_positive_lattice (b : ℝ) (hb : 0<b) (N : ℕ) :
    (∑ i ∈ Finset.range N, gaussian b ((i+1:ℕ):ℝ))≤Real.sqrt (Real.pi/b)/2 := by
  have ha : AntitoneOn (gaussian b) (Icc 0 (0+(N:ℝ))) :=
    (gaussian_antitone_nonneg b hb.le).mono (fun _ h => h.1)
  have hs := ha.sum_le_integral
  simp only [zero_add] at hs
  have hi : (∫ x in (0:ℝ)..N, gaussian b x)≤∫ x in Ioi (0:ℝ), gaussian b x := by
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤N)]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
      (Filter.Eventually.of_forall (fun x hx => hx.1))
  have he : (∫ x in Ioi (0:ℝ), gaussian b x)=Real.sqrt (Real.pi/b)/2 := integral_gaussian_Ioi b
  exact hs.trans (hi.trans_eq he)

/-- Complete finite Gaussian lattice bound; the integral is a pinned mathlib theorem. -/
theorem gaussian_symmetric_lattice (b : ℝ) (hb : 0<b) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-N:ℤ) N, gaussian b (k:ℝ))≤1+Real.sqrt (Real.pi/b) := by
  have heven : (fun k : ℤ => gaussian b (k:ℝ)).Even := by
    intro k
    simp [gaussian]
  rw [Finset.sum_Icc_of_even_eq_range heven N,Finset.sum_range_succ']
  have h := gaussian_positive_lattice b hb N
  norm_num [gaussian] at h ⊢
  nlinarith


theorem gaussian_finite_lattice (b : ℝ) (hb : 0<b) (S : Finset ℤ) :
    (∑ k ∈ S, gaussian b (k:ℝ))≤1+Real.sqrt (Real.pi/b) := by
  let N := S.sup Int.natAbs
  have hsub : S ⊆ Finset.Icc (-N:ℤ) N := by
    intro k hk
    have h : k.natAbs≤N := Finset.le_sup (f := Int.natAbs) hk
    have hc : (k.natAbs:ℤ)≤(N:ℤ) := by exact_mod_cast h
    have hh : |k|≤(N:ℤ) := by simpa only [Int.natCast_natAbs] using hc
    exact Finset.mem_Icc.mpr (abs_le.mp hh)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => (Real.exp_pos (-b*(k:ℝ)^2)).le)
  exact hs.trans (gaussian_symmetric_lattice b hb N)

end Campaign.PhaseTail
