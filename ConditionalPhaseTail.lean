module
public import SmallSliceExpectation
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.PhaseTail
open scoped BigOperators
open Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.TernaryAtom Campaign.TriangularHamming

/-- Complete prefix-slice tail, using actual slice expectations and derived bounded changes. -/
theorem small_actual_phase_tail {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (hJ : 3≤Fintype.card J) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (offset : Vec l → J → F3) (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) :
    badTieMass g columns offset negative T≤Real.exp (-((3:ℝ)^l)/800) := by
  let f := sliceTie g columns offset negative T
  let Z := sliceStatistic f
  have hr (a : Vec l) (w : J → F3) : 0≤f a w ∧ f a w≤1 := sliceTie_range g columns offset negative T a w
  have hmean : mean Z≤7/27 := by
    rw [show mean Z=mean (fun a => mean (f a)) from sliceStatistic_mean f]
    have h := mean_mono _ (fun _ : Vec l => (7/27:ℝ)) (fun a => sliceTie_expectation hJ g columns offset negative T a)
    simpa using h
  have hvar (w : Vec l → J → F3) : (∑ i, (Z w-blockMinimum Z i w)^2)≤1/(Fintype.card (Vec l):ℝ) :=
    separated_slice_energy f hr w
  have ht := indexed_concentration Z (1/(Fintype.card (Vec l):ℝ)) (1/20) (by positivity) (by norm_num) hvar
  have hbad : badTieMass g columns offset negative T=
      mean (fun w : Vec l → J → F3 => if (5/16:ℝ)<Z w then 1 else 0) := by
    unfold badTieMass
    rw [← mean_equiv (curryCube.symm : (Vec l → J → F3) ≃ ((Vec l × J) → F3))]
    simp_rw [actualTie_curried]
    rfl
  have hp : badTieMass g columns offset negative T≤tailMass Z (mean Z+1/20) := by
    rw [hbad]
    apply mean_mono
    intro w
    by_cases hb : (5/16:ℝ)<Z w
    · have hz : mean Z+1/20≤Z w := by linarith
      rw [if_pos hb,if_pos hz]
    · rw [if_neg hb]
      split_ifs <;> norm_num
  have hc : (Fintype.card (Vec l):ℝ)=(3:ℝ)^l := by simp [Vec,Fintype.card_pi,ZMod.card]
  rw [hc] at ht
  have ha : -((1/20:ℝ)^2)/(2*(1/(3:ℝ)^l))= -(3:ℝ)^l/800 := by field_simp; ring
  rw [ha] at ht
  exact hp.trans ht

/-- COMPLETE actual conditional phase-tail theorem for every singleton count s>=3.
All remaining hierarchy data, signs, offsets and integer residuals are fixed arbitrarily.
The probability is the literal uniform fraction of all A*s ternary phase assignments. -/
theorem actual_conditional_phase_tail {l n : ℕ} {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (hJ : 3≤Fintype.card J) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) :
    badTieMass g columns offset negative T≤Real.exp (-((3:ℝ)^l*Fintype.card J)/41164800) := by
  by_cases hlarge : 400≤Fintype.card J
  · exact large_actual_phase_tail hlarge g columns hinj offset negative T
  · have hs := small_actual_phase_tail hJ g columns offset negative T
    apply hs.trans
    apply Real.exp_le_exp.mpr
    have hJr : (Fintype.card J:ℝ)≤400 := by exact_mod_cast (show Fintype.card J≤400 by omega)
    have hp := mul_le_mul_of_nonneg_left hJr (by positivity : (0:ℝ)≤(3:ℝ)^l)
    nlinarith [show (0:ℝ)≤(3:ℝ)^l by positivity]

theorem badTieMass_card {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) :
    badTieMass g columns offset negative T=
      ((Finset.univ.filter (fun w : (Vec l × J) → F3 => (5/16:ℝ)<actualTie g columns offset negative T w)).card:ℝ)/
        (3:ℝ)^(3^l*Fintype.card J) := by
  classical
  simp [badTieMass,mean,Vec,Fintype.card_pi,ZMod.card]

/-- Zeroed-level finite phase model; the interior hierarchy realization is joined below. -/
theorem zeroed_level_phase_tail {l n : ℕ} {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (hn : 0<n) (hJ : 3≤Fintype.card J) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) :
    let base := replaceLevel g (splitCut l n hn) (fun _ _ => 0)
    ((Finset.univ.filter (fun w : (Vec l × J) → F3 => (5/16:ℝ)<actualTie base columns offset negative T w)).card:ℝ)/
      (3:ℝ)^(3^l*Fintype.card J) ≤ Real.exp (-((3:ℝ)^l*Fintype.card J)/41164800) := by
  dsimp only
  rw [← badTieMass_card]
  exact actual_conditional_phase_tail hJ _ columns hinj offset negative T

/-- Full interior-hierarchy join: every sampled phase array is physically realized,
AND its exact original-row bad-tie fraction has the claimed tail. -/
theorem conditional_hierarchy_phase_tail {l n : ℕ} {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (hl : 0<l) (hn : 0<n) (hJ : 3≤Fintype.card J) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) :
    let k := splitCut l n hn
    let base := replaceLevel g k (fun _ _ => 0)
    (∀ (w : (Vec l × J) → F3) (r : RowIndex (l+n)),
      ((T r+signedSum (negative (head r.1)) (rowOffset base columns offset r)
        (fun j => w (head r.1,j)) : ℤ):ℝ) =
      (T r:ℝ)+∑ j, orientation (negative (head r.1) j)*increment
        (r.2+offset (head r.1) j+kernel (replaceLevel g k (extendPhases hn columns (g k) w)) r.1 (columns j))) ∧
    ((Finset.univ.filter (fun w : (Vec l × J) → F3 => (5/16:ℝ)<actualTie base columns offset negative T w)).card:ℝ)/
      (3:ℝ)^(3^l*Fintype.card J) ≤ Real.exp (-((3:ℝ)^l*Fintype.card J)/41164800) := by
  dsimp only
  constructor
  · intro w r
    exact (actual_row_signed (replaceLevel g (splitCut l n hn) (fun _ _ => 0)) columns offset negative T w r).symm.trans
      (realized_original_row hl hn g columns hinj offset (fun a j => orientation (negative a j)) (fun r => (T r:ℝ)) w r)
  · exact zeroed_level_phase_tail hn hJ g columns hinj offset negative T

end Campaign.PhaseTail
