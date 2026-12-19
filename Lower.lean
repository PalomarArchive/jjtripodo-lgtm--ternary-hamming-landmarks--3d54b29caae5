module
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/- A direct energy proof. No orthogonal-array or dimension lemmas are needed. -/
namespace TernaryLower
open Finset
abbrev A := ZMod 3
variable {d : ℕ}
abbrev Word (d : ℕ) := Fin d → A
def diff (a b : A) : ℤ := if a ≠ b then 1 else 0
def gap (a b c : A) : ℤ := diff a b - diff a c
def tie (g : ℤ) : ℤ := if g = 0 then 1 else 0
def z (a b : A) : ℤ := if a = b then 2 else -1

theorem singleId : ∀ a b : A,
    z a b * z a b + 2 * z a b = 9 * tie (gap a (b+1) (b+2)) - 1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem pairId : ∀ a b c e : A,
    z a b * z c e = 3 * (tie (gap a (b+1) (b+2) + gap c (e+1) (e+2)) +
                            tie (gap a (b+1) (b+2) + gap c (e+2) (e+1))) - 2 := by decide

theorem shift : ∀ a : A, a+1 ≠ a+2 := by decide

theorem dist (w x y : Word d) :
    (hammingDist w x : ℤ) - hammingDist w y = ∑ i, gap (w i) (x i) (y i) := by
  have h (v : Word d) : (hammingDist w v : ℤ) = ∑ i, diff (w i) (v i) := by
    simp only [hammingDist, diff, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h, h, ← sum_sub_distrib]
  rfl

def Sat (S : Finset (Word d)) : Prop :=
  ∀ x y : Word d, x ≠ y →
    2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card

variable {S : Finset (Word d)}
theorem bound (h : Sat S) (x y : Word d) (hne : x ≠ y) :
    3 * ∑ w ∈ S, tie (∑ i, gap (w i) (x i) (y i)) ≤ (S.card : ℤ) := by
  simp only [← dist, tie, sub_eq_zero, Nat.cast_inj, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one]
  have hh := card_filter_add_card_filter_not (s := S) (fun w => hammingDist w x = hammingDist w y)
  have hh' := h x y hne
  exact (show ∀ a b n : ℕ, a+b=n → 2*n ≤ 3*b → 3*(a:ℤ) ≤ n by intros; omega) _ _ _ hh hh'

def one (i : Fin d) (u : A) : Word d := fun k => if k = i then u else 0
def two (i j : Fin d) (u v : A) : Word d :=
  fun k => if k = i then u else if k = j then v else 0

theorem diag (h : Sat S) (i : Fin d) (a : A) :
    ∑ w ∈ S, (z (w i) a * z (w i) a + 2 * z (w i) a) ≤ 2 * (S.card : ℤ) := by
  have hh := bound h (one i (a+1)) (one i (a+2)) (by
    intro e
    exact shift a (by simpa [one] using congrFun e i))
  have eq (w : Word d) : (∑ k, gap (w k) (one i (a+1) k) (one i (a+2) k)) =
      gap (w i) (a+1) (a+2) := by
    rw [sum_eq_single i]
    · simp [one]
    · intro k _ hk
      simp [one, hk, gap]
    · simp
  simp only [eq] at hh
  simp only [singleId, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  omega

theorem twoBound (h : Sat S) (i j : Fin d) (hij : i ≠ j) (a b c : A) :
    3 * ∑ w ∈ S, tie (gap (w i) (a+1) (a+2) + gap (w j) b c) ≤ (S.card : ℤ) := by
  have hh := bound h (two i j (a+1) b) (two i j (a+2) c) (by
    intro e
    exact shift a (by simpa [two] using congrFun e i))
  have eq (w : Word d) : (∑ k, gap (w k) (two i j (a+1) b k) (two i j (a+2) c k)) =
      gap (w i) (a+1) (a+2) + gap (w j) b c := by
    rw [← sum_erase_add _ _ (mem_univ i), sum_eq_single j, add_comm]
    · simp [two, hij.symm]
    · intro k hk hkj
      simp [two, (mem_erase.mp hk).1, hkj, gap]
    · simp [hij.symm]
  simpa only [eq] using hh

theorem cross (h : Sat S) (i j : Fin d) (hij : i ≠ j) (a b : A) :
    ∑ w ∈ S, z (w i) a * z (w j) b ≤ 0 := by
  have h₁ := twoBound h i j hij a (b+1) (b+2)
  have h₂ := twoBound h i j hij a (b+2) (b+1)
  simp only [pairId, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  omega

theorem energy (h : Sat S) (u : Word d) :
    ∑ w ∈ S, (1 + ∑ i, z (w i) (u i))^2 ≤ (S.card : ℤ)*(2*d+1) := by
  let Z (w : Word d) (i : Fin d) := z (w i) (u i)
  have row (i : Fin d) :
      ∑ w ∈ S, (Z w i * (∑ j, Z w j) + 2 * Z w i) ≤ 2 * (S.card : ℤ) := by
    have e (w : Word d) : Z w i * (∑ j, Z w j) + 2 * Z w i =
        (∑ j ∈ univ.erase i, Z w i * Z w j) + (Z w i * Z w i + 2 * Z w i) := by
      rw [mul_sum, ← sum_erase_add _ _ (mem_univ i), add_assoc]
    simp only [e, sum_add_distrib]
    rw [sum_comm]
    have off : (∑ j ∈ univ.erase i, ∑ w ∈ S, Z w i * Z w j) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      exact cross h i j (mem_erase.mp hj).1.symm (u i) (u j)
    have di := diag h i (u i)
    rw [sum_add_distrib] at di
    exact (add_le_add off di).trans (by simp)
  have e (w : Word d) : (1 + ∑ i, z (w i) (u i))^2 =
      1 + ∑ i, (Z w i * (∑ j, Z w j) + 2 * Z w i) := by
    change (1 + ∑ i, Z w i)^2 = _
    rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    ring
  simp only [e]
  rw [sum_add_distrib, sum_comm (s := S) (t := univ)]
  refine (add_le_add (le_refl _) (sum_le_sum (fun i _ => row i))).trans ?_
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

/-- A saturated ternary set has size at least 2d+1, including in dimensions 0 and 1. -/
theorem rao {d : ℕ} (S : Finset (Fin d → ZMod 3)) (hn : S.Nonempty)
    (hs : ∀ x y : Fin d → ZMod 3, x ≠ y →
      2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card) :
    2*d+1 ≤ S.card := by
  obtain ⟨u, hu⟩ := hn
  have e := energy (S := S) hs u
  have t := (single_le_sum (f := fun w : Word d => (1 + ∑ i, z (w i) (u i))^2)
    (fun w _ => sq_nonneg _) hu).trans e
  simp only [z, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  have h : 2 * (d : ℤ) + 1 ≤ S.card := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*(d : ℤ)+1 by omega)
    linarith
  omega

theorem center : ∀ a b : A, z a b + z a (b+1) + z a (b+2) = 0 := by decide

theorem zeroSum (f : Word d → A → ℤ)
    (hc : ∀ w a, f w a + f w (a+1) + f w (a+2) = 0)
    (hs : ∀ a, ∑ w ∈ S, f w a ≤ 0) (a : A) : ∑ w ∈ S, f w a = 0 := by
  have e : ∑ w ∈ S, (f w a + f w (a+1) + f w (a+2)) = 0 := by simp [hc]
  rw [sum_add_distrib, sum_add_distrib] at e
  have h₀ := hs a
  have h₁ := hs (a+1)
  have h₂ := hs (a+2)
  omega

theorem meanZero (h : Sat S) (i : Fin d) (a : A) :
    ∑ w ∈ S, z (w i) a = 0 := by
  apply zeroSum (S := S) (fun w b => z (w i) b) (fun w b => center (w i) b) _ a
  intro b
  have e : ∀ x y : A, z x y * z x y + 2 * z x y = 3 * z x y + 2 := by decide
  have t := diag h i b
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at t
  omega

/-- Every ordered pair of different columns has the uniform distribution. -/
theorem oa2 {d : ℕ} (S : Finset (Fin d → ZMod 3))
    (hs : ∀ x y : Fin d → ZMod 3, x ≠ y →
      2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card)
    (i j : Fin d) (hij : i ≠ j) (a b : ZMod 3) :
    9 * (S.filter (fun w => w i = a ∧ w j = b)).card = S.card := by
  have hc : (∑ w ∈ S, z (w i) a * z (w j) b) = 0 := by
    apply zeroSum (S := S) (fun w c => z (w i) c * z (w j) b) _ 
      (fun c => cross hs i j hij c b) a
    intro w c
    rw [← add_mul, ← add_mul, center, zero_mul]
  have e : ∀ x u y v : A, z x u * z y v + z x u + z y v + 1 =
      9 * (if x = u ∧ y = v then 1 else 0) := by decide
  have eq := sum_congr (s₁ := S) rfl (fun w _ => e (w i) a (w j) b)
  simp only [sum_add_distrib, hc, meanZero hs, zero_add, ← mul_sum, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one] at eq
  omega

theorem nine_dvd {d : ℕ} (hd : 2 ≤ d) (S : Finset (Fin d → ZMod 3))
    (hs : ∀ x y : Fin d → ZMod 3, x ≠ y →
      2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card) :
    9 ∣ S.card := by
  exact ⟨_, (oa2 S hs ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) 0 0).symm⟩

end TernaryLower
#print axioms TernaryLower.rao
#print axioms TernaryLower.oa2
#print axioms TernaryLower.nine_dvd

namespace TernaryLower
variable {d : ℕ}

/-- Saturation forces an external distinguisher for each pair of landmarks. -/
theorem external (hd : 2 ≤ d) (S : Finset (Fin d → ZMod 3)) (hn : S.Nonempty)
    (hs : ∀ x y : Fin d → ZMod 3, x ≠ y →
      2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card)
    (x y : Fin d → ZMod 3) (hxy : x ≠ y) :
    ∃ w ∈ S, w ≠ x ∧ w ≠ y ∧ hammingDist w x ≠ hammingDist w y := by
  have r := rao S hn hs
  have t := hs x y hxy
  by_contra! he
  have ht : S.filter (fun w => hammingDist w x ≠ hammingDist w y) ⊆ ({x,y} : Finset _) := by
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_filter.mp hw
    by_cases h₁ : w = x
    · simp [h₁]
    by_cases h₂ : w = y
    · simp [h₂]
    exact (hw₂ (he w hw₁ h₁ h₂)).elim
  have c := Finset.card_le_card ht
  simp only [Finset.card_insert_of_notMem (show x ∉ ({y} : Finset _) by simpa using hxy),
    Finset.card_singleton] at c
  omega

/-- The integer form of the logarithmic conclusion, conditional on the
polynomial dimension count. No real logarithm or rounding is required. -/
theorem logarithmic_tail (N h : ℕ)
    (count : N ≤ (h + (2*h)/3).choose ((2*h)/3)) : N^3 ≤ 2^(5*h) := by
  have a := count.trans (Nat.choose_le_two_pow _ _)
  calc
    N^3 ≤ (2^(h + (2*h)/3))^3 := Nat.pow_le_pow_left a _
    _ = 2^((h + (2*h)/3)*3) := (pow_mul _ _ _).symm
    _ ≤ 2^(5*h) := Nat.pow_le_pow_right (by decide) (by omega)
end TernaryLower
#print axioms TernaryLower.external
#print axioms TernaryLower.logarithmic_tail
