module
public import PatternTail
public import SmallSupports
public import CollisionLaw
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
open Campaign.TriangularHamming Campaign.FiniteConcentration Campaign.TernaryAtom
attribute [local instance] Classical.propDecidable

lemma sum_fintype_irrel {A B : Type*} [AddCommMonoid B] (I J : Fintype A) (f : A → B) :
    @Finset.sum A B _ (@Finset.univ A I) f=@Finset.sum A B _ (@Finset.univ A J) f := by
  exact congrArg (fun K : Fintype A=>@Finset.sum A B _ (@Finset.univ A K) f) (Subsingleton.elim I J)

lemma endpoint_integer_zero {d : ℕ} (w x y : Fin d → F3) :
    hammingDist w x=hammingDist w y ↔
      (∑j : {j : Fin d // j∈activeSupport x y},
        (if ((endpointPattern x y).2 j).1 then (-1:ℤ) else 1)*intStep (w j.1+((endpointPattern x y).2 j).2))=0 := by
  rw [hamming_equal_iff_real_difference,endpoint_distance_difference]
  norm_cast

lemma patternTie_actual_distance {m d : ℕ} (X : BlockSample m (Fin d)) (x y : Fin d → F3) :
    patternTie (endpointPattern x y) X=
      mean (fun r : RowIndex m=>if hammingDist (sampleRow X r) x=hammingDist (sampleRow X r) y then (1:ℝ) else 0) := by
  unfold patternTie blockTie restrictSample
  apply mean_congr
  intro r
  have he := endpoint_integer_zero (sampleRow X r) x y
  have hs : (∑j : {j : Fin d // j∈activeSupport x y},
      (if ((endpointPattern x y).2 j).1 then (-1:ℤ) else 1)*intStep (sampleRow X r j.1+((endpointPattern x y).2 j).2))=
      @Finset.sum {j : Fin d // j∈activeSupport x y} ℤ _ (@Finset.univ _ (Fintype.ofFinite _))
      (fun j=>(if ((endpointPattern x y).2 j).1 then (-1:ℤ) else 1)*intStep (r.2+(((endpointPattern x y).2 j).2+X.2.1 j.1)+kernel X.2.2 r.1 (X.1 j.1))) := by
    calc
      _ = @Finset.sum {j : Fin d // j∈activeSupport x y} ℤ _ (@Finset.univ _ (Fintype.ofFinite _))
        (fun j=>(if ((endpointPattern x y).2 j).1 then (-1:ℤ) else 1)*intStep (sampleRow X r j.1+((endpointPattern x y).2 j).2)) := sum_fintype_irrel _ _ _
      _=_ := by
        apply Finset.sum_congr rfl
        intro j _
        congr 2
        unfold sampleRow physicalRow symbol
        ring
  rw [hs] at he
  dsimp only [endpointPattern] at he ⊢
  change (if _=0 then (1:ℝ) else 0)=(if hammingDist (sampleRow X r) x=hammingDist (sampleRow X r) y then 1 else 0)
  exact if_congr he.symm rfl rfl

end Campaign.GlobalHamming
