module
public import Concentration
public import CoordinateEnergy
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.PhaseTail
open scoped BigOperators
open Campaign.FiniteConcentration Campaign.GaussianBudget

def reindexCube {I J A : Type*} (e : I ≃ J) : (I → A) ≃ (J → A) where
  toFun w j := w (e.symm j)
  invFun w i := w (e i)
  left_inv w := by funext i; simp
  right_inv w := by funext j; simp

theorem reindex_update {I J A : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (w : I → A) (i : I) (a : A) :
    reindexCube e (Function.update w i a)=Function.update (reindexCube e w) (e i) a := by
  funext j
  by_cases h : j=e i
  · subst j; simp [reindexCube]
  · have h' : e.symm j≠i := by intro he; apply h; simpa using congrArg e he
    simp [reindexCube,h,h']

theorem indexed_concentration {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (F : (I → A) → ℝ) (v u : ℝ) (hv : 0<v) (hu : 0≤u)
    (hvar : ∀ w, (∑ i, (F w-blockMinimum F i w)^2)≤v) :
    tailMass F (mean F+u)≤Real.exp (-(u^2)/(2*v)) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let G : Cube A (Fintype.card I) → ℝ := fun w => F (reindexCube e w)
  have hm : mean G=mean F := mean_equiv (reindexCube e) F
  have hmin (i : Fin (Fintype.card I)) (w : Cube A (Fintype.card I)) :
      coordinateMin G i w=blockMinimum F (e i) (reindexCube e w) := by
    unfold coordinateMin blockMinimum
    congr 1
    funext a
    exact congrArg F (reindex_update e w i a)
  have hg (w : Cube A (Fintype.card I)) : (∑ i, (G w-coordinateMin G i w)^2)≤v := by
    simp_rw [hmin]
    change (∑ i, (F (reindexCube e w)-blockMinimum F (e i) (reindexCube e w))^2)≤v
    rw [Equiv.sum_comp e (fun i => (F (reindexCube e w)-blockMinimum F i (reindexCube e w))^2)]
    exact hvar _
  have ht := finite_product_concentration (Fintype.card I) G v u hv hu hg
  rw [← tailMass_card,hm] at ht
  have he : tailMass G (mean F+u)=tailMass F (mean F+u) :=
    mean_equiv (reindexCube e) (fun w => if mean F+u≤F w then (1:ℝ) else 0)
  rw [he] at ht
  exact ht

/-- Averaging a literal coordinate of the full uniform product is exactly the alphabet average. -/
theorem mean_eval {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (i : I) (f : A → ℝ) : mean (fun w : I → A => f (w i))=mean f := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have h := mean_resample (Fintype.card I) (fun w : Cube A (Fintype.card I) => f (w (e.symm i))) (e.symm i)
  simp only [Function.update_self,mean_const] at h
  have he := mean_equiv (reindexCube e) (fun w : I → A => f (w i))
  exact he.symm.trans h.symm

end Campaign.PhaseTail
