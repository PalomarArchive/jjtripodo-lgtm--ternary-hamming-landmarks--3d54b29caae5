module
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Campaign.TernaryAtom

noncomputable def P (f : ℤ → ℝ) (k : ℤ) : ℝ := (f (k-1)+f k+f (k+1))/3
noncomputable def Q (f : ℤ → ℝ) (k : ℤ) : ℝ := (f (k-1)+2*f k+f (k+1))/4
noncomputable def delta (k : ℤ) : ℝ := if k=0 then 1 else 0

def SymmetricUnimodal (f : ℤ → ℝ) : Prop :=
  (∀ k, f (-k)=f k) ∧ (∀ n : ℕ, f (n+1)≤f n)

theorem delta_symmetricUnimodal : SymmetricUnimodal delta := by
  constructor
  · intro k; simp [delta]
  · intro n
    simp only [delta]
    split_ifs <;> norm_num at *
    all_goals omega

theorem symmetric_nat_antitone {f : ℤ → ℝ} (hf : SymmetricUnimodal f) :
    Antitone (fun n : ℕ => f n) := by
  exact antitone_nat_of_succ_le (fun n => by simpa using hf.2 n)

theorem symmetric_max {f : ℤ → ℝ} (hf : SymmetricUnimodal f) (k : ℤ) : f k≤f 0 := by
  cases k with
  | ofNat n => exact symmetric_nat_antitone hf (Nat.zero_le n)
  | negSucc n =>
    have h : f (Int.negSucc n)=f ((n+1:ℕ):ℤ) := by
      rw [show Int.negSucc n = -(((n+1:ℕ):ℤ)) by omega]
      exact hf.1 _
    rw [h]
    exact symmetric_nat_antitone hf (Nat.zero_le (n+1))

theorem P_symmetricUnimodal {f : ℤ → ℝ} (hf : SymmetricUnimodal f) : SymmetricUnimodal (P f) := by
  constructor
  · intro k
    have h1 : -k-1=-(k+1) := by omega
    have h2 : -k+1=-(k-1) := by omega
    simp only [P,h1,h2,hf.1]
    ring
  · intro n
    cases n with
    | zero =>
      have h12 := hf.2 1
      have hm := hf.1 1
      norm_num only [Nat.cast_zero,zero_add,zero_sub,zero_add,one_add_one_eq_two] at *
      dsimp [P]
      nlinarith
    | succ n =>
      have h := symmetric_nat_antitone hf (show n≤n+3 by omega)
      have h1 : ((n+1:ℕ):ℤ)-1=n := by omega
      have h2 : ((n+1:ℕ):ℤ)+1=n+2 := by omega
      have h3 : ((n+1:ℕ):ℤ)+1-1=n+1 := by omega
      have h4 : ((n+1:ℕ):ℤ)+1+1=n+3 := by omega
      dsimp [P]
      norm_num only [Nat.cast_add,Nat.cast_one] at h ⊢
      ring_nf at h ⊢
      linarith

theorem Q_symmetricUnimodal {f : ℤ → ℝ} (hf : SymmetricUnimodal f) : SymmetricUnimodal (Q f) := by
  constructor
  · intro k
    have h1 : -k-1=-(k+1) := by omega
    have h2 : -k+1=-(k-1) := by omega
    simp only [Q,h1,h2,hf.1]
    ring
  · intro n
    cases n with
    | zero =>
      have h02 := symmetric_nat_antitone hf (show 0≤2 by omega)
      have hm := hf.1 1
      dsimp [Q]
      norm_num only [Nat.cast_zero,zero_add,zero_sub,sub_self,one_add_one_eq_two] at *
      nlinarith
    | succ n =>
      have h0 := hf.2 n
      have h1 := hf.2 (n+1)
      have h2 := hf.2 (n+2)
      dsimp [Q]
      norm_num only [Nat.cast_add,Nat.cast_one] at h0 h1 h2 ⊢
      ring_nf at h0 h1 h2 ⊢
      linarith

theorem P_center_le_Q {f : ℤ → ℝ} (hf : SymmetricUnimodal f) : P f 0≤Q f 0 := by
  have hm := hf.1 1
  have h01 := hf.2 0
  norm_num only [Nat.cast_zero,zero_add] at h01
  simp only [P,Q,zero_sub,zero_add]
  nlinarith

theorem P_Q_commute (f : ℤ → ℝ) : P (Q f)=Q (P f) := by
  funext k
  simp only [P,Q]
  ring_nf

noncomputable def pIter : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0,f => f
  | n+1,f => P (pIter n f)
noncomputable def qIter : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0,f => f
  | n+1,f => Q (qIter n f)

theorem pIter_symmetricUnimodal (n : ℕ) {f : ℤ → ℝ} (hf : SymmetricUnimodal f) : SymmetricUnimodal (pIter n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact P_symmetricUnimodal ih

theorem qIter_symmetricUnimodal (n : ℕ) {f : ℤ → ℝ} (hf : SymmetricUnimodal f) : SymmetricUnimodal (qIter n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact Q_symmetricUnimodal ih

theorem Q_pIter (n : ℕ) (f : ℤ → ℝ) : Q (pIter n f)=pIter n (Q f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pIter,← P_Q_commute,ih]

theorem mixed_center_le (a b : ℕ) : pIter a (qIter b delta) 0≤qIter (a+b) delta 0 := by
  induction a generalizing b with
  | zero => simp [pIter]
  | succ a ih =>
    have hs := pIter_symmetricUnimodal a (qIter_symmetricUnimodal b delta_symmetricUnimodal)
    have h := P_center_le_Q hs
    rw [Q_pIter] at h
    change pIter (a+1) (qIter b delta) 0≤qIter (a+1+b) delta 0
    have hi := ih (b+1)
    change pIter a (Q (qIter b delta)) 0≤qIter (a+(b+1)) delta 0 at hi
    rw [show a+1+b=a+(b+1) by omega]
    exact h.trans hi

theorem ternary_atom_le_lazy_center (n : ℕ) (k : ℤ) : pIter n delta k≤qIter n delta 0 := by
  have hm := symmetric_max (pIter_symmetricUnimodal n delta_symmetricUnimodal) k
  have hc := mixed_center_le n 0
  simpa [qIter] using hm.trans hc

end Campaign.TernaryAtom
