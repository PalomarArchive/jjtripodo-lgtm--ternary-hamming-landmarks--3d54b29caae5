module
public import PatternPhysicalJoin
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

set_option synthInstance.maxSize 512
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration Campaign.TernaryAtom Campaign.PhaseTail

lemma nonzero_length_atom_third {n : ℕ} (hn : 0<n) (k : ℤ) : atomMass n k≤(1/3:ℝ) := by
  rw [atomMass_eq_iterate]
  calc
    _≤pIter n delta 0 := symmetric_max (pIter_symmetricUnimodal n delta_symmetricUnimodal) k
    _≤pIter 1 delta 0 := p_center_antitone hn
    _=1/3 := by norm_num [pIter,P,delta]

lemma finite_signed_third {n : ℕ} (hn : 0<n) (negative : Fin n → Bool) (offset : Fin n → F3) :
    mean (fun w : Cube F3 n=>if signedSum negative offset w=0 then (1:ℝ) else 0)≤1/3 := by
  have ht := nonzero_length_atom_third hn 0
  rw [←permuted_atomMass n (fun i=>signedShift (negative i) (offset i)) 0] at ht
  simp only [signedShift_step] at ht
  unfold signedSum
  apply le_of_eq_of_le ?_ ht
  exact mean_fintype_irrel _ _ _

lemma indexed_signed_third {J : Type*} [Fintype J] [DecidableEq J] (hn : 0<Fintype.card J)
    (negative : J → Bool) (offset : J → F3) :
    mean (fun w : J → F3=>if signedSum negative offset w=0 then (1:ℝ) else 0)≤1/3 := by
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  rw [←mean_equiv (reindexCube e)]
  simp_rw [signedSum_reindex]
  exact finite_signed_third hn (fun i=>negative (e i)) (fun i=>offset (e i))

lemma full_cube_ties {d : ℕ} (x y : Fin d → F3) (hxy : x≠y) :
    mean (fun w : Fin d → F3=>if hammingDist w x=hammingDist w y then (1:ℝ) else 0)≤1/3 := by
  classical
  let A := {j : Fin d // j∈activeSupport x y}
  let neg : A → Bool := fun j=>((endpointPattern x y).2 j).1
  let off : A → F3 := fun j=>((endpointPattern x y).2 j).2
  let F : (A → F3) → ℝ := fun w=>if signedSum neg off w=0 then 1 else 0
  have hcard : 0<Fintype.card A := by
    have hc : Fintype.card A=(activeSupport x y).card := by simp [A,Fintype.card_subtype]
    rw [hc]
    exact hammingDist_pos.mpr hxy
  have ht := indexed_signed_third hcard neg off
  have hm := function_restriction_mean (fun j : Fin d=>j∈activeSupport x y) F
  have hfun : (fun w : Fin d → F3=>if hammingDist w x=hammingDist w y then (1:ℝ) else 0)=
      (fun w=>F (fun j=>w j.1)) := by
    funext w
    have he := endpoint_integer_zero w x y
    have hs : signedSum neg off (fun j=>w j.1)=
      ∑j : A,(if neg j then (-1:ℤ) else 1)*intStep (w j.1+off j) := by
      unfold signedSum
      apply Finset.sum_congr rfl
      intro j _
      rw [add_comm (off j) (w j.1)]
    unfold F
    rw [hs]
    by_cases h : hammingDist w x=hammingDist w y
    · rw [if_pos h,if_pos (he.mp h)]
    · rw [if_neg h,if_neg (mt he.mpr h)]
  rw [hfun]
  apply le_of_eq_of_le ?_ ht
  exact hm.trans (mean_fintype_irrel _ _ F)

end Campaign.GlobalHamming
