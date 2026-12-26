import QuantumCommon.PhaseDerivative

noncomputable section
namespace QuantumCommon
open Real

private theorem phase_log_bounds {n p k t : ℝ} (hn : 0 < n) (hp : 0 < p) (he : p-n=t*k) :
    k/(2*p)*t ≤ -(log (n/p)/2) ∧ -(log (n/p)/2) ≤ k/(2*n)*t := by
  have hl := log_le_sub_one_of_pos (div_pos hn hp)
  have hu := log_le_sub_one_of_pos (div_pos hp hn)
  rw [← inv_div,log_inv,inv_div] at hu
  have h₁ : n/p - 1 = -(k/(2*p)*t)*2 := by field_simp; linarith
  have h₂ : p/n - 1 = k/(2*n)*t*2 := by field_simp; linarith
  constructor <;> linarith only [hl,hu,h₁,h₂]

theorem phase_ratio_uniform {S : Set (ℝ × ℝ)} {N P K T : ℝ × ℝ → ℝ}
    (hS : IsCompact S)
    (hc : ∀ p ∈ S, ContinuousAt N p ∧ ContinuousAt P p ∧ ContinuousAt K p)
    (hp : ∀ p ∈ S, 0 < N p ∧ 0 < P p ∧ 0 < K p ∧ 0 ≤ T p ∧ P p - N p = T p * K p) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ p ∈ S,
      l*T p ≤ -(log (N p/P p)/2) ∧ -(log (N p/P p)/2) ≤ u*T p := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1,1,one_pos,one_pos,by simp [h]⟩
  have hl : ContinuousOn (fun p => K p/(2*P p)) S := by
    intro p h'
    obtain ⟨_,hP,hK⟩ := hc p h'
    have h₀ := (hp p h').2.1
    exact (hK.div₀ (continuousAt_const.mul hP) (mul_pos (by norm_num) h₀).ne').continuousWithinAt
  have hu : ContinuousOn (fun p => K p/(2*N p)) S := by
    intro p h'
    obtain ⟨hN,_,hK⟩ := hc p h'
    have h₀ := (hp p h').1
    exact (hK.div₀ (continuousAt_const.mul hN) (mul_pos (by norm_num) h₀).ne').continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := hS.exists_isMinOn h hl
  obtain ⟨w,hw,hw'⟩ := hS.exists_isMaxOn h hu
  obtain ⟨_,hP,hK,_⟩ := hp z hz
  obtain ⟨hN,_,hK',_⟩ := hp w hw
  refine ⟨K z/(2*P z), K w/(2*N w), by positivity, by positivity, fun p h' => ?_⟩
  obtain ⟨hn,hp',_,ht,he⟩ := hp p h'
  obtain ⟨h₁,h₂⟩ := phase_log_bounds hn hp' he
  exact ⟨(mul_le_mul_of_nonneg_right (hz' h') ht).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right (hw' h') ht)⟩

end QuantumCommon
