module
public import PhaseTailControls
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.FullTable
open scoped BigOperators
open Campaign.TriangularHamming Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.PhaseTail

@[simp] theorem cutPrefix_prefixRead {l n : ℕ} (hn : 0<n)
    (p : Prefix (l+n) (splitCut l n hn)) : cutPrefix hn (prefixRead hn p)=p := by funext i; rfl

abbrev LevelTable (l n : ℕ) (hn : 0<n) :=
  Prefix (l+n) (splitCut l n hn) → Suffix (l+n) (splitCut l n hn) → F3

def readSelected {l n : ℕ} {J : Type*} (hn : 0<n) (columns : J → Vec (l+n))
    (H : LevelTable l n hn) (x : Vec l × J) : F3 :=
  H (cutPrefix hn x.1) (suffix (columns x.2) (splitCut l n hn))

theorem read_extend {l n : ℕ} {J : Type*} (hn : 0<n) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (H : LevelTable l n hn) (w : (Vec l × J) → F3) :
    readSelected hn columns (extendPhases hn columns H w)=w := by
  funext x
  exact extendPhases_at hn columns hinj H w x.1 x.2

/-- Overwrite, retaining the old selected entries, is exactly reversible on the FULL table. -/
theorem extend_restore {l n : ℕ} {J : Type*} (hn : 0<n) (columns : J → Vec (l+n))
    (H : LevelTable l n hn) (w : (Vec l × J) → F3) :
    extendPhases hn columns (extendPhases hn columns H w) (readSelected hn columns H)=H := by
  classical
  funext p s
  by_cases hs : ∃ j, suffix (columns j) (splitCut l n hn)=s
  · rw [extendPhases,dif_pos hs]
    unfold readSelected
    rw [cutPrefix_prefixRead,Classical.choose_spec hs]
  · rw [extendPhases,dif_neg hs,extendPhases,dif_neg hs]

/-- Literal coordinate-swap bijection. This pays independence/disintegration,
not just surjectivity of possible selected phase values. -/
noncomputable def tableSwap {l n : ℕ} {J : Type*} (hn : 0<n) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j))) :
    Equiv.Perm (LevelTable l n hn × ((Vec l × J) → F3)) where
  toFun x := (extendPhases hn columns x.1 x.2,readSelected hn columns x.1)
  invFun x := (extendPhases hn columns x.1 x.2,readSelected hn columns x.1)
  left_inv x := Prod.ext (extend_restore hn columns x.1 x.2) (read_extend hn columns hinj x.1 x.2)
  right_inv x := Prod.ext (extend_restore hn columns x.1 x.2) (read_extend hn columns hinj x.1 x.2)

/-- Exact uniform full-table law, derived by bijective finite averaging. -/
theorem full_table_disintegration {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (hn : 0<n) (columns : J → Vec (l+n)) (hinj : Function.Injective (fun j => tail (columns j)))
    (F : LevelTable l n hn → ℝ) :
    mean (fun H => mean (fun w : (Vec l × J) → F3 => F (extendPhases hn columns H w)))=mean F := by
  rw [← mean_prod (fun x : LevelTable l n hn × ((Vec l × J) → F3) => F (extendPhases hn columns x.1 x.2))]
  have he := mean_equiv (tableSwap hn columns hinj) (fun x : LevelTable l n hn × ((Vec l × J) → F3) => F x.1)
  change mean (fun x : LevelTable l n hn × ((Vec l × J) → F3) => F (extendPhases hn columns x.1 x.2))=mean (fun x : LevelTable l n hn × ((Vec l × J) → F3) => F x.1) at he
  rw [he,mean_prod]
  simp

end Campaign.FullTable
