module
public import InjectionMarginal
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
open Campaign.TriangularHamming Campaign.FiniteConcentration Campaign.FullTable Campaign.TernaryAtom
attribute [local instance] Classical.propDecidable

/-- Swap one actual dependent-array coordinate with an independent copy. -/
def dependentSwap {I : Type*} [DecidableEq I] (A : I → Type*) (k : I) :
    Equiv.Perm ((∀ i, A i) × A k) where
  toFun x := (Function.update x.1 k x.2,x.1 k)
  invFun x := (Function.update x.1 k x.2,x.1 k)
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp

theorem dependent_uniform_resampling {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (k : I) (F : (∀ i, A i) → ℝ) :
    mean (fun g => mean (fun a : A k => F (Function.update g k a)))=mean F := by
  rw [← mean_prod (fun x : (∀ i, A i) × A k => F (Function.update x.1 k x.2))]
  have he := mean_equiv (dependentSwap A k) (fun x : (∀ i, A i) × A k => F x.1)
  change mean (fun x : (∀ i, A i) × A k => F (Function.update x.1 k x.2))=mean (fun x : (∀ i, A i) × A k => F x.1) at he
  rw [he,mean_prod]
  simp

noncomputable def blockTie {m : ℕ} {L : Type*} [Fintype L] (g : Phases m)
    (columns : L → Vec m) (offset : L → F3) (negative : L → Bool) : ℝ :=
  mean (fun r : RowIndex m => if (∑ j : L, (if negative j then (-1:ℤ) else 1)*
    intStep (r.2+offset j+kernel g r.1 (columns j)))=0 then 1 else 0)

@[simp] theorem fullTie_eq_blockTie {l n : ℕ} {L : Type*} [Fintype L] (hn : 0<n)
    (g : Phases (l+n)) (H : LevelTable l n hn) (columns : L → Vec (l+n))
    (offset : L → F3) (negative : L → Bool) :
    fullTie hn g H columns (fun _ j => offset j) (fun _ j => negative j)=
      blockTie (replaceLevel g (splitCut l n hn) H) columns offset negative := rfl

/-- Average the actual full dependent hierarchy, not only a supplied good level. -/
theorem hierarchy_singleton_tail {l n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hl : 0<l) (hn : 0<n) (columns : L → Vec (l+n))
    (hs : 3≤Fintype.card (Singletons columns)) (offset : L → F3) (negative : L → Bool) :
    mean (fun g : Phases (l+n) => if (5/16:ℝ)<blockTie g columns offset negative then 1 else 0)≤
      Real.exp (-((3:ℝ)^l*Fintype.card (Singletons columns))/41164800) := by
  rw [← dependent_uniform_resampling (fun k : Fin (l+n) => Prefix (l+n) k → Suffix (l+n) k → F3)
    (splitCut l n hn)]
  have ht (g : Phases (l+n)) := full_table_phase_tail hl hn g columns hs (fun _ j => offset j) (fun _ j => negative j)
  simp only [fullTie_eq_blockTie] at ht
  have hu := mean_mono _ (fun _ : Phases (l+n) =>
    Real.exp (-((3:ℝ)^l*Fintype.card (Singletons columns))/41164800)) ht
  simp only [mean_const,replaceLevel] at hu
  convert hu using 1

end Campaign.GlobalHamming
