module
public import BlockGram
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Campaign.TriangularHamming
open scoped BigOperators

def replaceLevel {m : ℕ} (g : Phases m) (k : Fin m)
    (h : Prefix m k → Suffix m k → F3) : Phases m := Function.update g k h

theorem kernel_replaceLevel {m : ℕ} (g : Phases m) (k : Fin m) (hk : 0 < k.val)
    (h : Prefix m k → Suffix m k → F3) (u v : Vec m) :
    kernel (replaceLevel g k h) u v =
      kernel g u v + h (pre u k) (suffix v k) - g k (pre u k) (suffix v k) := by
  unfold kernel
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.val),
      replaceLevel g k h j (pre u j) (suffix v j)) =
    (∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.val), g j (pre u j) (suffix v j)) +
      (h (pre u k) (suffix v k) - g k (pre u k) (suffix v k)) := by
    calc
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.val),
        (g j (pre u j) (suffix v j) + if j = k then
          h (pre u k) (suffix v k) - g k (pre u k) (suffix v k) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = k
        · subst j; simp [replaceLevel]
        · simp [replaceLevel, hj]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hk]
  rw [hsum]
  ring

theorem kernel_phase_decomposition {m : ℕ} (g : Phases m) (k : Fin m) (hk : 0 < k.val)
    (h : Prefix m k → Suffix m k → F3) (u v : Vec m) :
    kernel (replaceLevel g k h) u v =
      kernel (replaceLevel g k (fun _ _ => 0)) u v + h (pre u k) (suffix v k) := by
  rw [kernel_replaceLevel g k hk h, kernel_replaceLevel g k hk]
  ring

/-- Actual phase-table replacement yields the literal signed increment, not an assumed linear model. -/
theorem actual_increment_representation {m : ℕ} (g : Phases m) (k : Fin m) (hk : 0 < k.val)
    (h : Prefix m k → Suffix m k → F3) (u v : Vec m) (z c : F3) (e : ℝ) :
    e * increment (z+c+kernel (replaceLevel g k h) u v) =
      ∑ t : Fin 2,
        (e * basis t (z+c+kernel (replaceLevel g k (fun _ _ => 0)) u v)) *
          phaseVector (h (pre u k) (suffix v k)) t := by
  rw [kernel_phase_decomposition g k hk, ← add_assoc, ternary_addition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

def splitCut (l n : ℕ) (hn : 0 < n) : Fin (l+n) := ⟨l, by omega⟩

def cutPrefix {l n : ℕ} (hn : 0 < n) (a : Vec l) : Prefix (l+n) (splitCut l n hn) :=
  fun i => a ⟨i.val.val, i.property⟩

theorem cutPrefix_head {l n : ℕ} (hn : 0 < n) (u : Vec (l+n)) :
    cutPrefix hn (head u) = pre u (splitCut l n hn) := by
  funext i
  unfold cutPrefix head pre
  congr 1

noncomputable def hierarchyVector {l n : ℕ} {J : Type*} (hn : 0 < n)
    (columns : J → Vec (l+n))
    (h : Prefix (l+n) (splitCut l n hn) → Suffix (l+n) (splitCut l n hn) → F3)
    (c : Vec l × (J × Fin 2)) : ℝ :=
  phaseVector (h (cutPrefix hn c.1) (suffix (columns c.2.1) (splitCut l n hn))) c.2.2

/-- Every prefix/column variable in the actual hierarchy participates in the literal D·w identity. -/
theorem hierarchy_matrix_representation {l n : ℕ} {J : Type*} [Fintype J]
    (hl : 0 < l) (hn : 0 < n) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (h : Prefix (l+n) (splitCut l n hn) → Suffix (l+n) (splitCut l n hn) → F3)
    (r : RowIndex (l+n)) :
    (∑ c : Vec l × (J × Fin 2),
      blockD (replaceLevel g (splitCut l n hn) (fun _ _ => 0)) columns offset sign r c *
        hierarchyVector hn columns h c) =
    ∑ j : J, sign (head r.1) j *
      increment (r.2 + offset (head r.1) j +
        kernel (replaceLevel g (splitCut l n hn) h) r.1 (columns j)) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [blockD_actual, ite_mul, zero_mul]
  have heq (a : Vec l) :
      (∑ c : J × Fin 2,
        (if head r.1 = a then
          sign a c.1 * basis c.2
            (r.2 + offset a c.1 + kernel (replaceLevel g (splitCut l n hn) (fun _ _ => 0)) r.1 (columns c.1)) *
              hierarchyVector hn columns h (a,c)
          else 0)) =
      if head r.1 = a then
        ∑ c : J × Fin 2,
          sign a c.1 * basis c.2
            (r.2 + offset a c.1 + kernel (replaceLevel g (splitCut l n hn) (fun _ _ => 0)) r.1 (columns c.1)) *
              hierarchyVector hn columns h (a,c)
      else 0 := by
    by_cases ha : head r.1 = a <;> simp [ha]
  simp_rw [heq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hierarchyVector, cutPrefix_head]
  exact (actual_increment_representation g (splitCut l n hn) hl h r.1 (columns j) r.2
    (offset (head r.1) j) (sign (head r.1) j)).symm

end Campaign.TriangularHamming
