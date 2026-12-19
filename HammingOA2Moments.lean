module
public import HammingPhysicalReduction
public import Mathlib.Tactic.NormNum
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace TernaryLower
open Finset
abbrev TernaryWord (d : ℕ) := Fin d → ZMod 3

def Saturated {d : ℕ} (S : Finset (TernaryWord d)) : Prop :=
  ∀ x y, x ≠ y →
    2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card

/-- OA2 yields the entire rational two-coordinate integration rule. -/
theorem sum_two_columns {d : ℕ} (S : Finset (TernaryWord d))
    (hs : Saturated S) (i j : Fin d) (hij : i ≠ j) (f : ZMod 3 × ZMod 3 → ℚ) :
    (∑ w : ↥S, f (w.1 i,w.1 j)) = (S.card : ℚ)/9 * ∑ p, f p := by
  classical
  rw [Finset.sum_coe_sort S (fun w : TernaryWord d => f (w i,w j))]
  rw [← Finset.sum_fiberwise' S (fun w => (w i,w j)) f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.sum_const, nsmul_eq_mul]
  have he : S.filter (fun w => (w i,w j) = p) =
      S.filter (fun w => w i = p.1 ∧ w j = p.2) := by
    ext w
    simp [Prod.ext_iff]
  rw [he]
  have h := oa2 S hs i j hij p.1 p.2
  have hh : (9:ℚ) * ((S.filter (fun w => w i = p.1 ∧ w j = p.2)).card : ℚ) = S.card := by
    exact_mod_cast h
  have hdv : ((S.filter (fun w => w i = p.1 ∧ w j = p.2)).card : ℚ) = (S.card : ℚ)/9 := by linarith
  rw [hdv]

/-- Either coordinate of the two-column integration rule is uniform. -/
theorem sum_one_column {d : ℕ} (S : Finset (TernaryWord d))
    (hd : 2 ≤ d) (hs : Saturated S) (i : Fin d) (f : ZMod 3 → ℚ) :
    (∑ w : ↥S, f (w.1 i)) = (S.card : ℚ)/3 * ∑ p, f p := by
  classical
  let j : Fin d := if i = ⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hij : i ≠ j := by
    intro eq
    by_cases h0 : i = ⟨0,by omega⟩
    · simp [j,h0] at eq
    · simp [j,h0] at eq
  have h := sum_two_columns S hs i j hij (fun p => f p.1)
  change (∑ w : ↥S, f (w.1 i)) = _ at h
  rw [h, Fintype.sum_prod_type]
  simp [ZMod.card]
  rw [← Finset.mul_sum]
  ring

def contrast (b : Bool) (x : ZMod 3) : ℚ :=
  if b then (if x = 2 then -2 else 1)
  else (if x = 0 then 1 else if x = 1 then -1 else 0)

def contrastWeight (b : Bool) : ℚ := if b then 1/2 else 3/2

private theorem contrast_sum : ∀ b, (∑ x : ZMod 3, contrast b x) = 0 := by decide +kernel

private theorem contrast_pair : ∀ b c, contrastWeight b *
    (∑ x : ZMod 3, contrast b x * contrast c x) = if b = c then 3 else 0 := by decide +kernel

theorem contrast_kernel : ∀ x y : ZMod 3,
    (∑ b : Bool, contrastWeight b * contrast b x * contrast b y) =
      if x = y then 2 else -1 := by decide +kernel

/-- The three-point diagonal basis has one constant and two contrasts per
coordinate. The physical readout uses the exact ordinary Hamming distances. -/
abbrev ContrastIndex (d : ℕ) := Option (Fin d × Bool)

def contrastValue {d : ℕ} (w : TernaryWord d) : ContrastIndex d → ℚ
  | none => 1
  | some q => contrast q.2 (w q.1)

def basisWeight {d : ℕ} : ContrastIndex d → ℚ
  | none => 1
  | some q => contrastWeight q.2

theorem OA2_contrast_moment {d : ℕ} (S : Finset (TernaryWord d)) (hd : 2 ≤ d)
    (hs : Saturated S) (a b : ContrastIndex d) :
    (∑ w : ↥S, (basisWeight a * contrastValue w.1 a) * contrastValue w.1 b) =
      if a = b then (S.card : ℚ) else 0 := by
  classical
  cases a with
  | none =>
    cases b with
    | none => simp [basisWeight,contrastValue]
    | some q =>
      simp [basisWeight, contrastValue]
      change (∑ w : ↥S, contrast q.2 (w.1 q.1)) = 0
      rw [sum_one_column S hd hs q.1, contrast_sum,mul_zero]
  | some p =>
    cases b with
    | none =>
      simp only [basisWeight,contrastValue,mul_one,Option.some_ne_none,if_false]
      rw [← Finset.mul_sum, sum_one_column S hd hs p.1, contrast_sum]
      simp
    | some q =>
      simp only [basisWeight,contrastValue,Option.some.injEq]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      by_cases e : p.1 = q.1
      · rw [←e, sum_one_column S hd hs p.1 (fun z => contrast p.2 z * contrast q.2 z)]
        rw [← mul_assoc, mul_comm (contrastWeight p.2), mul_assoc, contrast_pair]
        have he : p = q ↔ p.2 = q.2 := ⟨congrArg Prod.snd, fun z => Prod.ext e z⟩
        simp [he]
      · have h := sum_two_columns S hs p.1 q.1 e (fun x => contrast p.2 x.1 * contrast q.2 x.2)
        rw [h, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, contrast_sum, mul_zero, Finset.sum_const_zero]
        have hne : p ≠ q := fun e' => e (congrArg Prod.fst e')
        simp [hne]

end TernaryLower
#print axioms TernaryLower.OA2_contrast_moment
