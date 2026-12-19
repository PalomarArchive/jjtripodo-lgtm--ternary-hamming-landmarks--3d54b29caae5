module
public import PhysicalEndpoints
public import CollisionLaw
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
set_option maxHeartbeats 800000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

lemma distance_difference_active {d : ℕ} (w x y : Fin d → F3) :
    (hammingDist w x:ℝ)-(hammingDist w y:ℝ)=
      ∑j∈activeSupport x y,(letterDistance (w j) (x j)-letterDistance (w j) (y j)) := by
  rw [hamming_real_sum,hamming_real_sum,←Finset.sum_sub_distrib]
  unfold activeSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : x j=y j <;> simp [h]

lemma hamming_equal_iff_real_difference {d : ℕ} (w x y : Fin d → F3) :
    hammingDist w x=hammingDist w y ↔ (hammingDist w x:ℝ)-(hammingDist w y:ℝ)=0 := by
  rw [sub_eq_zero,Nat.cast_inj]

lemma single_endpoint_table (a b : F3) (hab : a≠b) :
    (∑q : F3, if letterDistance q a=letterDistance q b then (1:ℝ) else 0)=1 := by
  rw [sum_three]
  rcases f3_cases a with rfl|rfl|rfl <;> rcases f3_cases b with rfl|rfl|rfl <;>
    simp_all +decide [letterDistance]

lemma pair_endpoint_table (a b c e : F3) (hab : a≠b) (hce : c≠e) :
    (∑q : F3 × F3, if letterDistance q.1 a-letterDistance q.1 b+
      (letterDistance q.2 c-letterDistance q.2 e)=0 then (1:ℝ) else 0)=3 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_three]
  rcases f3_cases a with rfl|rfl|rfl <;> rcases f3_cases b with rfl|rfl|rfl <;>
    rcases f3_cases c with rfl|rfl|rfl <;> rcases f3_cases e with rfl|rfl|rfl <;>
    simp_all +decide [letterDistance] <;> norm_num

lemma one_coordinate_tie_mean {m d : ℕ} (x : BlockSample m (Fin d)) (j : Fin d)
    (a b : F3) (hab : a≠b) :
    mean (fun r : RowIndex m=>if letterDistance (sampleRow x r j) a=letterDistance (sampleRow x r j) b then (1:ℝ) else 0)=1/3 := by
  unfold mean
  rw [sum_by_fibers (fun r : RowIndex m=>sampleRow x r j) (fun q=>if letterDistance q a=letterDistance q b then (1:ℝ) else 0)]
  have hc (q : F3) : Fintype.card {r : RowIndex m // sampleRow x r j=q}=3^m := single_count x.2.2 (x.1 j) (x.2.1 j) q
  simp_rw [hc]
  rw [←Finset.mul_sum,single_endpoint_table a b hab,row_index_card]
  push_cast
  have hp : (3:ℝ)^m≠0 := by positivity
  field_simp

lemma two_coordinate_tie_mean {m d : ℕ} (hm : 0<m) (x : BlockSample m (Fin d))
    (j k : Fin d) (hjk : j≠k) (a b c e : F3) (hab : a≠b) (hce : c≠e) :
    mean (fun r : RowIndex m=>if letterDistance (sampleRow x r j) a-letterDistance (sampleRow x r j) b+
      (letterDistance (sampleRow x r k) c-letterDistance (sampleRow x r k) e)=0 then (1:ℝ) else 0)=1/3 := by
  unfold mean
  rw [sum_by_fibers (fun r : RowIndex m=>(sampleRow x r j,sampleRow x r k))
    (fun q : F3 × F3=>if letterDistance q.1 a-letterDistance q.1 b+(letterDistance q.2 c-letterDistance q.2 e)=0 then (1:ℝ) else 0)]
  have hc (q : F3 × F3) : Fintype.card {r : RowIndex m // (sampleRow x r j,sampleRow x r k)=q}=3^m/3 := by
    rcases q with ⟨u,v⟩
    simpa only [Prod.mk.injEq,sampleRow,physicalRow] using pair_count x.2.2 (x.1 j) (x.1 k) (x.1.injective.ne hjk) (x.2.1 j) (x.2.1 k) u v
  simp_rw [hc]
  rw [←Finset.mul_sum,pair_endpoint_table a b c e hab hce,row_index_card]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [pow_succ]
  have hdiv : (3^n*3:ℕ)/3=3^n := by omega
  rw [hdiv]
  push_cast
  have hp : (3:ℝ)^n≠0 := by positivity
  field_simp

lemma small_support_block_ties {m d : ℕ} (hm : 0<m) (X : BlockSample m (Fin d))
    (x y : Fin d → F3) (hxy : x≠y) (hr : hammingDist x y≤2) :
    mean (fun r : RowIndex m=>if hammingDist (sampleRow X r) x=hammingDist (sampleRow X r) y then (1:ℝ) else 0)=1/3 := by
  have hs0 : 0<(activeSupport x y).card := hammingDist_pos.mpr hxy
  have hsr : (activeSupport x y).card≤2 := hr
  rcases (show (activeSupport x y).card=1 ∨ (activeSupport x y).card=2 by omega) with h1|h2
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
    have hab : x j≠y j := by
      have hh : j∈activeSupport x y := by simp [hj]
      exact (Finset.mem_filter.mp hh).2
    have he (r : RowIndex m) : hammingDist (sampleRow X r) x=hammingDist (sampleRow X r) y ↔
        letterDistance (sampleRow X r j) (x j)=letterDistance (sampleRow X r j) (y j) := by
      rw [hamming_equal_iff_real_difference,distance_difference_active,hj,Finset.sum_singleton,sub_eq_zero]
    simp_rw [he]
    exact one_coordinate_tie_mean X j (x j) (y j) hab
  · obtain ⟨j,k,hjk,hjkS⟩ := Finset.card_eq_two.mp h2
    have hab : x j≠y j := by
      have hh : j∈activeSupport x y := by simp [hjkS]
      exact (Finset.mem_filter.mp hh).2
    have hce : x k≠y k := by
      have hh : k∈activeSupport x y := by simp [hjkS]
      exact (Finset.mem_filter.mp hh).2
    have he (r : RowIndex m) : hammingDist (sampleRow X r) x=hammingDist (sampleRow X r) y ↔
        letterDistance (sampleRow X r j) (x j)-letterDistance (sampleRow X r j) (y j)+
        (letterDistance (sampleRow X r k) (x k)-letterDistance (sampleRow X r k) (y k))=0 := by
      rw [hamming_equal_iff_real_difference,distance_difference_active,hjkS]
      simp only [Finset.sum_pair hjk]
    simp_rw [he]
    exact two_coordinate_tie_mean hm X j k hjk (x j) (y j) (x k) (y k) hab hce

end Campaign.GlobalHamming
