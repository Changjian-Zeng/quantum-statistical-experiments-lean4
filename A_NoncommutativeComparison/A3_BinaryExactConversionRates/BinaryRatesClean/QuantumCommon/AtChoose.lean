import QuantumCommon.AtWord
import QuantumCommon.AtMatch
noncomputable section
namespace QuantumCommon
open Real Finset
set_option maxHeartbeats 1400000


theorem atWord_exp {J : Type} {n : ℕ} (hn : 0 < n) (A : J → ℝ) (f : Fin n → J)
    (p : ℝ) : (∏ i, exp (-p*A (f i))) = exp (-(p*n)*atAvg A f) := by
  rw [← Real.exp_sum,← mul_sum,← atAvg_mul hn A f]
  congr 1
  ring

theorem atWord_cos {J : Type} {n : ℕ} (hn : 0 < n) (A : J → ℝ) (f : Fin n → J)
    (p : ℝ) : (∏ i, exp (-p*A (f i)/2)) = exp (-(p*n)*atAvg A f/2) := by
  rw [← Real.exp_sum,← sum_div,← mul_sum,← atAvg_mul hn A f]
  congr 1
  ring

theorem atGrid_choose {J : Type} {A B C : J → ℝ} {G : ℝ → Prop}
    {D E x y e z δ p γ K : ℝ} {L : ℕ}
    (hG : AtRound L e G) (he : 0 ≤ e) (hl : 0 < L)
    (hd : 0 ≤ D) (hf : 0 ≤ E) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∀ j, A j ∈ Set.Icc (0:ℝ) D) (hb : ∀ j, B j ∈ Set.Icc (0:ℝ) E)
    (h : ∀ u v, G u → G v → ∃ j, C j + u*(A j-x) + v*(B j-y) ≤ z+δ)
    (hp : 0 < p) (hk : 0 < K)
    (hw : δ+(D+E)*(1+e)/(2*L)+2*log K/(p*↑(L^2:ℕ)) ≤ γ) :
    ∃ f : Fin (L^2) → J, let M := p*↑(L^2:ℕ)
      exp (-M*γ/2)*K*exp (-M*z/2) ≤
        sqrt (jdTagShare (exp (-M*x)/K) ((∏ i, exp (-p*A (f i)))/K)) *
        sqrt (jdTagShare (exp (-M*y)/K) ((∏ i, exp (-p*B (f i)))/K)) *
        ∏ i, exp (-p*C (f i)/2) := by
  obtain ⟨f,hf'⟩ := atGrid_word hG he hl hd hf hx hy ha hb h
  have hn : 0 < L^2 := by positivity
  let M : ℝ := p*↑(L^2:ℕ)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨f,?_⟩
  dsimp only
  rw [atWord_exp hn,atWord_exp hn,atWord_cos hn,mul_comm _ K,mul_assoc,← exp_add,
      show -M*γ/2 + -M*z/2 = -M*(z+γ)/2 by ring]
  apply (jdTag_log hm hk _ _ _ _ _ _).mpr
  unfold M
  linarith only [hf',hw]

end QuantumCommon
