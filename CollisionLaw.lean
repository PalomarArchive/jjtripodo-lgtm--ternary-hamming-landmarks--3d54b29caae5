module
public import GlobalEvents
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
open Campaign.FiniteConcentration Campaign.TriangularHamming Campaign.PhaseTail
attribute [local instance] Classical.propDecidable

def sampleRow {m d : ℕ} (x : BlockSample m (Fin d)) (r : RowIndex m) : Fin d → F3 :=
  physicalRow x.2.2 x.1 x.2.1 r

def rowShiftEquiv {m d : ℕ} (g : Phases m) (columns : Fin d → Vec m) (r : RowIndex m) :
    (Fin d → F3) ≃ (Fin d → F3) where
  toFun c := physicalRow g columns c r
  invFun w j := w j-r.2-kernel g r.1 (columns j)
  left_inv c := by funext j; simp only [physicalRow,symbol]; ring
  right_inv w := by funext j; simp only [physicalRow,symbol]; ring

theorem row_shift_uniform {m d : ℕ} (g : Phases m) (columns : Fin d → Vec m) (r : RowIndex m)
    (w : Fin d → F3) :
    mean (fun c : Fin d → F3 => if physicalRow g columns c r=w then (1:ℝ) else 0)=1/(3:ℝ)^d := by
  have he := mean_equiv (rowShiftEquiv g columns r) (fun v => if v=w then (1:ℝ) else 0)
  change mean (fun c : Fin d → F3 => if physicalRow g columns c r=w then (1:ℝ) else 0)=_ at he
  rw [he]
  simp [mean,ZMod.card]

theorem block_row_uniform {m d : ℕ} (hd : d≤3^m) (r : RowIndex m) (w : Fin d → F3) :
    mean (fun x : BlockSample m (Fin d) => if sampleRow x r=w then (1:ℝ) else 0)=1/(3:ℝ)^d := by
  letI : Nonempty (Fin d ↪ Vec m) := Function.Embedding.nonempty_of_card_le (by simpa [Vec,Fintype.card_pi,ZMod.card] using hd)
  rw [mean_prod]
  have he (e : Fin d ↪ Vec m) :
      mean (fun x : (Fin d → F3) × Phases m => if sampleRow (e,x) r=w then (1:ℝ) else 0)=1/(3:ℝ)^d := by
    rw [mean_prod,mean_comm]
    simp only [sampleRow]
    have hh := mean_congr _ (fun _ : Phases m => 1/(3:ℝ)^d) (fun g=>row_shift_uniform g e r w)
    exact hh.trans (mean_const _)
  simp_rw [he]
  exact mean_const _

theorem mean_two_coordinates {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (i j : I) (hij : i≠j) (F : A → A → ℝ) :
    mean (fun w : I → A => F (w i) (w j))=mean (fun a => mean (F a)) := by
  rw [←dependent_uniform_resampling (fun _ : I => A) i]
  simp only [Function.update_self,Function.update_of_ne hij.symm]
  rw [mean_comm]
  apply mean_congr
  intro a
  exact mean_eval j (F a)

theorem cross_block_collision {m d t : ℕ} (hd : d≤3^m) (i j : Fin t) (hij : i≠j)
    (r s : RowIndex m) :
    mean (fun W : Fin t → BlockSample m (Fin d) => if sampleRow (W i) r=sampleRow (W j) s then (1:ℝ) else 0)=1/(3:ℝ)^d := by
  letI : Nonempty (Fin d ↪ Vec m) := Function.Embedding.nonempty_of_card_le (by simpa [Vec,Fintype.card_pi,ZMod.card] using hd)
  rw [mean_two_coordinates i j hij (fun x y : BlockSample m (Fin d)=>if sampleRow x r=sampleRow y s then (1:ℝ) else 0)]
  have he (x : BlockSample m (Fin d)) :
      mean (fun y : BlockSample m (Fin d) => if sampleRow x r=sampleRow y s then (1:ℝ) else 0)=1/(3:ℝ)^d := by
    have hh (y : BlockSample m (Fin d)) :
        (if sampleRow x r=sampleRow y s then (1:ℝ) else 0)=(if sampleRow y s=sampleRow x r then (1:ℝ) else 0) := by
      by_cases h : sampleRow x r=sampleRow y s
      · simp [h]
      · simp [h,Ne.symm h]
    exact (mean_congr _ _ hh).trans (block_row_uniform hd s (sampleRow x r))
  simp_rw [he]
  exact mean_const _

def CrossCollision {m d t : ℕ} (W : Fin t → BlockSample m (Fin d)) : Prop :=
  ∃i j : Fin t, i≠j ∧ ∃r s : RowIndex m,sampleRow (W i) r=sampleRow (W j) s

theorem cross_collision_union {m d t : ℕ} (hd : d≤3^m) :
    eventMass (fun W : Fin t → BlockSample m (Fin d) => CrossCollision W)≤
      (t:ℝ)^2*(3*(3:ℝ)^m)^2/(3:ℝ)^d := by
  classical
  letI : Nonempty (Fin d ↪ Vec m) := Function.Embedding.nonempty_of_card_le (by simpa [Vec,Fintype.card_pi,ZMod.card] using hd)
  let J := (Fin t × Fin t) × (RowIndex m × RowIndex m)
  let P (q : J) (W : Fin t → BlockSample m (Fin d)) :=
    q.1.1≠q.1.2 ∧ sampleRow (W q.1.1) q.2.1=sampleRow (W q.1.2) q.2.2
  have he (W : Fin t → BlockSample m (Fin d)) : CrossCollision W ↔ ∃q : J,P q W := by
    constructor
    · rintro ⟨i,j,hij,r,s,heq⟩; exact ⟨((i,j),(r,s)),hij,heq⟩
    · rintro ⟨⟨⟨i,j⟩,r,s⟩,hij,heq⟩; exact ⟨i,j,hij,r,s,heq⟩
  have hfun : (fun W : Fin t → BlockSample m (Fin d)=>CrossCollision W)=(fun W=>∃q : J,P q W) := by
    funext W; exact propext (he W)
  rw [hfun]
  have hb := eventMass_union P
  have hq (q : J) : eventMass (P q)≤1/(3:ℝ)^d := by
    by_cases hij : q.1.1=q.1.2
    · simp [eventMass,indicator,P,hij,mean]
    · have hh : eventMass (P q)≤eventMass (fun W : Fin t → BlockSample m (Fin d)=>sampleRow (W q.1.1) q.2.1=sampleRow (W q.1.2) q.2.2) := eventMass_mono (fun _ h=>h.2)
      apply hh.trans
      rw [eventMass_mean_ite]
      exact (cross_block_collision hd q.1.1 q.1.2 hij q.2.1 q.2.2).le
  have hu := Finset.sum_le_sum (fun q (_ : q∈Finset.univ) => hq q)
  have hc : (Fintype.card J:ℝ)*(1/(3:ℝ)^d)=(t:ℝ)^2*(3*(3:ℝ)^m)^2/(3:ℝ)^d := by
    simp [J,RowIndex,Vec,Fintype.card_pi,ZMod.card]
    ring
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc] at hu
  exact hb.trans hu

end Campaign.GlobalHamming
