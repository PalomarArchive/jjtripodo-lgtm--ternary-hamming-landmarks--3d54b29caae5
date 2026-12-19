module
public import LazyBinomial
public import ProductEntropy
public import Triangular
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.TernaryAtom
open scoped BigOperators
open Campaign.FiniteConcentration Campaign.TriangularHamming

def intStep (a : F3) : ℤ := if a=0 then 0 else if a=1 then 1 else -1

def walk (n : ℕ) (w : Cube F3 n) : ℤ := ∑ i, intStep (w i)

noncomputable def atomMass (n : ℕ) (k : ℤ) : ℝ :=
  mean (fun w : Cube F3 n => if walk n w=k then 1 else 0)

theorem walk_cons (n : ℕ) (a : F3) (w : Cube F3 n) :
    walk (n+1) (Fin.cons a w)=intStep a+walk n w := by simp [walk,Fin.sum_univ_succ]

theorem mean_three (f : F3 → ℝ) : mean f=(f 0+f 1+f 2)/3 := by
  unfold mean
  change (∑ a : Fin 3, f a)/(3:ℝ)=_
  rw [Fin.sum_univ_three]

theorem atomMass_zero (k : ℤ) : atomMass 0 k=delta k := by
  simp [atomMass,walk,delta,eq_comm]

/-- The recurrence is derived from the actual uniform finite cube and literal integer sum. -/
theorem atomMass_succ (n : ℕ) (k : ℤ) : atomMass (n+1) k=P (atomMass n) k := by
  unfold atomMass
  rw [mean_cons]
  have hp (a : F3) (w : Cube F3 n) :
      (if walk (n+1) (Fin.cons a w)=k then (1:ℝ) else 0)=
      if walk n w=k-intStep a then 1 else 0 := by
    rw [walk_cons]
    congr 1
    apply propext
    omega
  simp_rw [hp]
  rw [mean_three]
  simp +decide [intStep,P]
  ring

theorem atomMass_eq_iterate (n : ℕ) : atomMass n=pIter n delta := by
  induction n with
  | zero => funext k; exact atomMass_zero k
  | succ n ih => funext k; rw [atomMass_succ,ih]; rfl

theorem atomMass_card (n : ℕ) (k : ℤ) :
    atomMass n k=((Finset.univ.filter (fun w : Cube F3 n => walk n w=k)).card : ℝ)/(3:ℝ)^n := by
  classical
  simp [atomMass,mean,Cube,Fintype.card_pi,ZMod.card]

/-- COMPLETE all-length/all-integer-shift atom bound for the actual ternary walk. -/
theorem ternary_walk_atom (n : ℕ) (k : ℤ) :
    ((Finset.univ.filter (fun w : Cube F3 n => walk n w=k)).card : ℝ)/(3:ℝ)^n
      ≤1/Real.sqrt ((n:ℝ)+1) := by
  rw [← atomMass_card,atomMass_eq_iterate]
  exact ternary_operator_atom_bound n k

/-- The weaker convention used by the written Hamming proof follows for every positive length. -/
theorem ternary_walk_atom_written (n : ℕ) (hn : 0<n) (k : ℤ) :
    atomMass n k≤1/Real.sqrt (n:ℝ) := by
  have h := ternary_walk_atom n k
  rw [← atomMass_card] at h
  apply h.trans
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    (Real.sqrt_le_sqrt (by linarith : (n:ℝ)≤(n:ℝ)+1))

end Campaign.TernaryAtom
