module
public import ActualTriangularBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Campaign.GaussianBudget
open scoped BigOperators
open Campaign.FiniteConcentration Campaign.TriangularHamming

def prefixRead {l n : ℕ} (hn : 0<n) (p : Prefix (l+n) (splitCut l n hn)) : Vec l :=
  fun i => p ⟨Fin.castAdd n i, by exact i.isLt⟩

@[simp] theorem prefixRead_cutPrefix {l n : ℕ} (hn : 0<n) (a : Vec l) :
    prefixRead hn (cutPrefix hn a)=a := by funext i; rfl

theorem selected_suffix_injective {l n : ℕ} {J : Type*} (hn : 0<n)
    (columns : J → Vec (l+n)) (hinj : Function.Injective (fun j => tail (columns j))) :
    Function.Injective (fun j => suffix (columns j) (splitCut l n hn)) := by
  intro j k h
  apply hinj
  funext i
  exact congrFun h ⟨Fin.natAdd l i, by change l≤l+i.val; omega⟩

/-- Only the selected suffix entries are changed; all other entries retain the supplied table. -/
noncomputable def extendPhases {l n : ℕ} {J : Type*} (hn : 0<n)
    (columns : J → Vec (l+n))
    (old : Prefix (l+n) (splitCut l n hn) → Suffix (l+n) (splitCut l n hn) → F3)
    (w : (Vec l × J) → F3)
    (p : Prefix (l+n) (splitCut l n hn)) (s : Suffix (l+n) (splitCut l n hn)) : F3 := by
  classical
  exact if h : ∃ j, suffix (columns j) (splitCut l n hn)=s then w (prefixRead hn p,Classical.choose h) else old p s

theorem extendPhases_at {l n : ℕ} {J : Type*} (hn : 0<n)
    (columns : J → Vec (l+n)) (hinj : Function.Injective (fun j => tail (columns j)))
    (old : Prefix (l+n) (splitCut l n hn) → Suffix (l+n) (splitCut l n hn) → F3)
    (w : (Vec l × J) → F3) (a : Vec l) (j : J) :
    extendPhases hn columns old w (cutPrefix hn a) (suffix (columns j) (splitCut l n hn))=w (a,j) := by
  classical
  have hex : ∃ k, suffix (columns k) (splitCut l n hn)=suffix (columns j) (splitCut l n hn) := ⟨j,rfl⟩
  rw [extendPhases,dif_pos hex,prefixRead_cutPrefix]
  have hj : Classical.choose hex=j := selected_suffix_injective hn columns hinj (Classical.choose_spec hex)
  rw [hj]

theorem extendPhases_off {l n : ℕ} {J : Type*} (hn : 0<n)
    (columns : J → Vec (l+n))
    (old : Prefix (l+n) (splitCut l n hn) → Suffix (l+n) (splitCut l n hn) → F3)
    (w : (Vec l × J) → F3) (p : Prefix (l+n) (splitCut l n hn))
    (s : Suffix (l+n) (splitCut l n hn)) (hs : ∀ j, suffix (columns j) (splitCut l n hn)≠s) :
    extendPhases hn columns old w p s=old p s := by
  rw [extendPhases,dif_neg (by simpa using hs)]

/-- Every independent selected phase array is realized by an actual hierarchy replacement. -/
theorem realized_original_row {l n : ℕ} {J : Type*} [Fintype J]
    (hl : 0<l) (hn : 0<n) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ) (T : RowIndex (l+n) → ℝ)
    (w : (Vec l × J) → F3) (r : RowIndex (l+n)) :
    let k := splitCut l n hn
    let h := extendPhases hn columns (g k) w
    rowValue (actualD (replaceLevel g k (fun _ _ => 0)) columns offset sign) T phaseVector w r =
      T r+∑ j, sign (head r.1) j*increment (r.2+offset (head r.1) j+
        kernel (replaceLevel g k h) r.1 (columns j)) := by
  dsimp only
  rw [actual_rowValue]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [kernel_phase_decomposition g (splitCut l n hn) hl (extendPhases hn columns (g (splitCut l n hn)) w)]
  rw [← cutPrefix_head hn r.1,extendPhases_at hn columns hinj]
  congr 2
  ring

/-- The standard sqrt(s)-normalized Gaussian is exactly the formal statistic. -/
theorem gaussian_normalized (s x : ℝ) (hs : 0<s) :
    gaussian (100/s) x=Real.exp (-100*(x/Real.sqrt s)^2) := by
  unfold gaussian
  congr 1
  rw [div_pow,Real.sq_sqrt hs.le]
  ring

end Campaign.GaussianBudget
