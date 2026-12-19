module
public import LogMGF
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.FiniteConcentration
open scoped BigOperators Topology
open Filter

/-- The Herbst step is proved, including the right-hand limit at zero. -/
theorem herbst_differential_bound (K K' : ℝ → ℝ) (v : ℝ)
    (hder : ∀ t, HasDerivAt K (K' t) t) (hzero : K 0=0)
    (hent : ∀ t, 0<t → t*K' t-K t ≤ t^2*v/2) :
    ∀ t, 0≤t → K t ≤ t*K' 0 + t^2*v/2 := by
  let G : ℝ → ℝ := fun t => K t/t-(v/2)*t
  have hG (x : ℝ) (hx : 0<x) :
      HasDerivAt G ((x*K' x-K x)/x^2-v/2) x := by
    have hd := ((hder x).div (hasDerivAt_id x) (ne_of_gt hx)).sub
      ((hasDerivAt_id x).const_mul (v/2))
    convert hd using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hanti : AntitoneOn G (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx
      exact (hG x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0<x := by simpa using hx
      exact (hG x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0<x := by simpa using hx
      rw [(hG x hx').deriv]
      have hb := hent x hx'
      have hdiv : (x*K' x-K x)/x^2 ≤ v/2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hx')).mpr
        nlinarith
      linarith
  have hlimK : Tendsto (fun t : ℝ => K t/t) (𝓝[>] (0:ℝ)) (𝓝 (K' 0)) := by
    simpa [hzero,smul_eq_mul,div_eq_mul_inv,mul_comm] using (hder 0).tendsto_slope_zero_right
  have hlimG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (K' 0)) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [G] using hlimK.sub (tendsto_const_nhds.mul hid (a := v/2))
  intro t ht
  by_cases ht0 : t=0
  · simp [ht0,hzero]
  have htp : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hGt : G t ≤ K' 0 := by
    apply ge_of_tendsto hlimG
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds htp).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hanti hx htp hxt.le
  have hb := (div_le_iff₀ htp).mp (show K t/t ≤ K' 0+(v/2)*t by dsimp [G] at hGt; linarith)
  nlinarith

theorem logMGF_bound {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (F : Cube A n → ℝ) (v t : ℝ) (ht : 0≤t)
    (hvar : ∀ w, (∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v) :
    logMGF F t ≤ t*mean F+t^2*v/2 := by
  simpa only [logMGFPrime_zero] using
    herbst_differential_bound (logMGF F) (logMGFPrime F) v (hasDerivAt_logMGF F)
      (logMGF_zero F) (fun t ht => logMGF_entropy_differential n F v t ht.le hvar) t ht

end Campaign.FiniteConcentration
