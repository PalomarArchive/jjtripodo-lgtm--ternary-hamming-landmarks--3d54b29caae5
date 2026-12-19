module
public import ActiveSampler
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

set_option maxHeartbeats 400000
set_option maxRecDepth 10000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.FiniteConcentration
attribute [local instance 1000000] Classical.propDecidable

theorem mean_sum {I A : Type*} [Fintype I] [Fintype A] (f : I → A → ℝ) :
    mean (fun a => ∑ i, f i a)=∑ i,mean (f i) := by
  simp only [mean,Finset.sum_div]
  rw [Finset.sum_comm]

theorem mean_product_functions {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (f : I → A → ℝ) :
    mean (fun w : I → A => ∏ i, f i (w i))=∏ i, mean (f i) := by
  simp only [mean,← Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow]
  rw [Finset.prod_div_distrib]
  simp

theorem indicator_exists_le_sum {I : Type*} [Fintype I] (P : I → Prop) :
    (if ∃i,P i then (1:ℝ) else 0)≤∑i,if P i then (1:ℝ) else 0 := by
  split_ifs with h
  · obtain ⟨i,hi⟩ := h
    calc
      (1:ℝ)=(if P i then 1 else 0) := by simp [hi]
      _≤∑j,if P j then (1:ℝ) else 0 := Finset.single_le_sum (f:=fun j=>if P j then (1:ℝ) else 0) (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

theorem mean_exists_le_sum {I A : Type*} [Fintype I] [Fintype A] (P : I → A → Prop) :
    mean (fun a => if ∃i,P i a then (1:ℝ) else 0)≤∑i,mean (fun a => if P i a then (1:ℝ) else 0) := by
  rw [← mean_sum]
  exact mean_mono _ _ (fun a => indicator_exists_le_sum (fun i => P i a))

theorem indicator_forall_eq_product {I : Type*} [Fintype I] (P : I → Prop) :
    (if ∀i,P i then (1:ℝ) else 0)=∏i,if P i then (1:ℝ) else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem independent_subset_event {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (s : Finset I) (P : A → Prop) :
    mean (fun w : I → A => if ∀i∈s,P (w i) then (1:ℝ) else 0)=
      (mean (fun a => if P a then (1:ℝ) else 0))^s.card := by
  have he : (fun w : I → A => if ∀i∈s,P (w i) then (1:ℝ) else 0)=
      (fun w => if ∀i : {i : I // i∈s},P (w i) then (1:ℝ) else 0) := by funext w; simp
  rw [he]
  have hh := function_restriction_mean (A:=A) (fun i=>i∈s) (fun w => if ∀i : {i : I // i∈s},P (w i) then (1:ℝ) else 0)
  rw [hh]
  simp_rw [indicator_forall_eq_product]
  have ht := mean_product_functions (fun _ : {i : I // i∈s} => fun a : A => if P a then (1:ℝ) else 0)
  have hcard : Fintype.card {i : I // i∈s}=s.card := by simp [Fintype.card_subtype]
  simp only [Finset.prod_const,Finset.card_univ,hcard] at ht
  convert ht using 1
  congr 1
  exact Subsingleton.elim _ _

/-- An actual h-subset of bad coordinates is selected from the realized finite set. -/
theorem many_bad_iff_subset {I : Type*} [Fintype I] [DecidableEq I] (P : I → Prop) (h : ℕ) :
    h≤(Finset.univ.filter P).card ↔ ∃s : {s : Finset I // s.card=h},∀i∈s.1,P i := by
  constructor
  · intro hh
    obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq hh
    exact ⟨⟨s,hcard⟩,fun i hi => (Finset.mem_filter.mp (hs hi)).2⟩
  · rintro ⟨s,hs⟩
    rw [←s.2]
    exact Finset.card_le_card (by intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs i hi⟩)

theorem independent_many_bad_bound {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (P : A → Prop) (h : ℕ) (p : ℝ) (hp : 0≤p)
    (hP : mean (fun a => if P a then (1:ℝ) else 0)≤p) :
    mean (fun w : I → A => if h≤(Finset.univ.filter (fun i=>P (w i))).card then (1:ℝ) else 0)≤
      (2:ℝ)^Fintype.card I*p^h := by
  let S := {s : Finset I // s.card=h}
  letI : Fintype S := Fintype.ofFinite S
  have he : (fun w : I → A => if h≤(Finset.univ.filter (fun i=>P (w i))).card then (1:ℝ) else 0)=
      (fun w => if ∃s : S,∀i∈s.1,P (w i) then (1:ℝ) else 0) := by
    funext w
    simp only [many_bad_iff_subset (fun i=>P (w i)) h]
    rfl
  rw [he]
  have hb := mean_mono
    (fun w : I → A => if ∃s : S,∀i∈s.1,P (w i) then (1:ℝ) else 0)
    (fun w : I → A => ∑s : S,if ∀i∈s.1,P (w i) then (1:ℝ) else 0)
    (fun w=>indicator_exists_le_sum (fun s : S=>∀i∈s.1,P (w i)))
  unfold mean at hb
  rw [Finset.sum_comm] at hb
  simp only [Finset.sum_div] at hb

  have hs (s : S) :
      mean (fun w : I → A => if ∀i∈s.1,P (w i) then (1:ℝ) else 0)≤p^h := by
    rw [independent_subset_event,s.2]
    exact pow_le_pow_left₀ (mean_nonneg _ (fun a=>by split_ifs <;> norm_num)) hP h
  have hu := Finset.sum_le_sum (fun s (_ : s∈Finset.univ) => hs s)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  have hc : (Fintype.card S:ℝ)≤(2:ℝ)^Fintype.card I := by
    exact_mod_cast (show Fintype.card S≤2^Fintype.card I by
      calc
        _≤Fintype.card (Finset I) := Fintype.card_le_of_injective (fun s : S=>s.1) Subtype.val_injective
        _=_ := Fintype.card_finset)
  have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg hp h)
  unfold mean at hu ⊢
  simp only [Finset.sum_div] at hu ⊢
  exact hb.trans (hu.trans hm)

end Campaign.GlobalHamming
