module
public import PatternCounting
public import Mathlib.InformationTheory.Hamming
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration Campaign.TernaryAtom
attribute [local instance] Classical.propDecidable

def activeSupport {d : ℕ} (x y : Fin d → F3) : Finset (Fin d) :=
  Finset.univ.filter (fun j=>x j≠y j)

def endpointPattern {d : ℕ} (x y : Fin d → F3) : Pattern d (hammingDist x y) :=
  ⟨⟨activeSupport x y,rfl⟩,fun j=>(decide (y j.1=x j.1+1),x j.1+y j.1)⟩

lemma hamming_real_sum {d : ℕ} (w x : Fin d → F3) :
    (hammingDist w x:ℝ)=∑j,letterDistance (w j) (x j) := by
  unfold hammingDist
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : w j=x j <;> simp [letterDistance,he]

lemma endpoint_distance_difference {d : ℕ} (w x y : Fin d → F3) :
    (hammingDist w x:ℝ)-(hammingDist w y:ℝ)=
      ∑j : {j : Fin d // j∈activeSupport x y},
        ((if ((endpointPattern x y).2 j).1 then (-1:ℤ) else 1)*
          intStep (w j.1+((endpointPattern x y).2 j).2):ℤ) := by
  rw [hamming_real_sum,hamming_real_sum,←Finset.sum_sub_distrib]
  have hs : (∑j,(letterDistance (w j) (x j)-letterDistance (w j) (y j)))=
      ∑j : {j : Fin d // j∈activeSupport x y},(letterDistance (w j.1) (x j.1)-letterDistance (w j.1) (y j.1)) := by
    rw [←Finset.sum_subtype (activeSupport x y) (fun j=>Iff.rfl) (fun j=>letterDistance (w j) (x j)-letterDistance (w j) (y j))]
    unfold activeSupport
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : x j=y j <;> simp [he]
  rw [hs]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have hxy : x j.1≠y j.1 := (Finset.mem_filter.mp j.2).2
  rw [literal_endpoint_increment _ _ _ hxy]
  simp only [endpointPattern,endpointSign,intStep_real]
  split_ifs <;> simp_all

end Campaign.GlobalHamming
