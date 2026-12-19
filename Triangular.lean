module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Campaign.TriangularHamming
open scoped BigOperators
abbrev F3 := ZMod 3
abbrev Vec (m : ℕ) := Fin m → F3
abbrev Prefix (m : ℕ) (l : Fin m) := {i : Fin m // i < l} → F3
abbrev Suffix (m : ℕ) (l : Fin m) := {i : Fin m // l ≤ i} → F3
abbrev Phases (m : ℕ) := (l : Fin m) → Prefix m l → Suffix m l → F3

def pre {m : ℕ} (u : Vec m) (l : Fin m) : Prefix m l := fun i => u i

def suffix {m : ℕ} (v : Vec m) (l : Fin m) : Suffix m l := fun i => v i

def dot {m : ℕ} (u v : Vec m) : F3 := ∑ i, u i * v i

def kernel {m : ℕ} (g : Phases m) (u v : Vec m) : F3 :=
  dot u v + ∑ l ∈ Finset.univ.filter (fun l : Fin m => 0 < l.val), g l (pre u l) (suffix v l)

def shift {m : ℕ} (k : Fin m) (a : F3) (u : Vec m) : Vec m :=
  Function.update u k (u k + a)

@[simp] theorem shift_at {m} (k : Fin m) (a : F3) (u : Vec m) :
    shift k a u k = u k + a := by simp [shift]

@[simp] theorem shift_away {m} (k i : Fin m) (a : F3) (u : Vec m) (h : i ≠ k) :
    shift k a u i = u i := by simp [shift, h]

@[simp] theorem shift_shift {m} (k : Fin m) (a b : F3) (u : Vec m) :
    shift k b (shift k a u) = shift k (a+b) u := by
  funext i
  by_cases h : i = k
  · subst i; simp [add_assoc]
  · simp [h]

@[simp] theorem shift_zero {m} (k : Fin m) (u : Vec m) : shift k 0 u = u := by
  funext i; by_cases h : i = k
  · subst i; simp
  · simp [h]

theorem dot_shift_left {m} (k : Fin m) (a : F3) (u v : Vec m) :
    dot (shift k a u) v = dot u v + a * v k := by
  unfold dot
  calc
    (∑ i, shift k a u i * v i) = ∑ i, (u i * v i + if i = k then a * v k else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = k
      · subst i; simp; ring
      · simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem dot_comm {m} (u v : Vec m) : dot u v = dot v u := by
  unfold dot; apply Finset.sum_congr rfl; intro i _; ring

theorem dot_shift_right {m} (k : Fin m) (a : F3) (u v : Vec m) :
    dot u (shift k a v) = dot u v + a * u k := by
  rw [dot_comm, dot_shift_left, dot_comm v u]

theorem prefix_shift {m} (u : Vec m) (l k : Fin m) (a : F3) (h : l ≤ k) :
    pre (shift k a u) l = pre u l := by
  funext i; apply shift_away
  exact ne_of_lt (lt_of_lt_of_le i.property h)

theorem suffix_shift {m} (v : Vec m) (l k : Fin m) (a : F3) (h : k < l) :
    suffix (shift k a v) l = suffix v l := by
  funext i; apply shift_away
  exact ne_of_gt (lt_of_lt_of_le h i.property)

theorem column_shift {m} (g : Phases m) (v w : Vec m) (k : Fin m)
    (hhigh : ∀ i, k < i → v i = w i) (u : Vec m) (a : F3) :
    kernel g (shift k a u) v - kernel g (shift k a u) w =
      kernel g u v - kernel g u w + a * (v k - w k) := by
  have hphase : (∑ l ∈ Finset.univ.filter (fun l : Fin m => 0 < l.val),
      (g l (pre (shift k a u) l) (suffix v l) -
      g l (pre (shift k a u) l) (suffix w l))) =
    ∑ l ∈ Finset.univ.filter (fun l : Fin m => 0 < l.val),
      (g l (pre u l) (suffix v l) - g l (pre u l) (suffix w l)) := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : l ≤ k
    · rw [prefix_shift u l k a h]
    · have hs : suffix v l = suffix w l := by
        funext i; exact hhigh i (lt_of_lt_of_le (lt_of_not_ge h) i.property)
      simp [hs]
  simp only [Finset.sum_sub_distrib] at hphase
  unfold kernel
  rw [dot_shift_left, dot_shift_left]
  linear_combination hphase

theorem row_shift {m} (g : Phases m) (u w : Vec m) (k : Fin m)
    (hlow : ∀ i, i < k → u i = w i) (v : Vec m) (a : F3) :
    kernel g u (shift k a v) - kernel g w (shift k a v) =
      kernel g u v - kernel g w v + a * (u k - w k) := by
  have hphase : (∑ l ∈ Finset.univ.filter (fun l : Fin m => 0 < l.val),
      (g l (pre u l) (suffix (shift k a v) l) -
      g l (pre w l) (suffix (shift k a v) l))) =
    ∑ l ∈ Finset.univ.filter (fun l : Fin m => 0 < l.val),
      (g l (pre u l) (suffix v l) - g l (pre w l) (suffix v l)) := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : k < l
    · rw [suffix_shift v l k a h]
    · have hp : pre u l = pre w l := by
        funext i; exact hlow i (lt_of_lt_of_le i.property (le_of_not_gt h))
      simp [hp]
  simp only [Finset.sum_sub_distrib] at hphase
  unfold kernel
  rw [dot_shift_right, dot_shift_right]
  linear_combination hphase

end Campaign.TriangularHamming
