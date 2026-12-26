import QuantumCommon.AtStep
noncomputable section
namespace QuantumCommon
open Real Finset
set_option maxHeartbeats 1400000


def atAvg {J : Type} {n : ℕ} (A : J → ℝ) (f : Fin n → J) := (∑ i, A (f i))/(n:ℝ)

theorem atAvg_mul {J : Type} {n : ℕ} (hn : 0 < n) (A : J → ℝ) (f : Fin n → J) :
    (n:ℝ) * atAvg A f = ∑ i, A (f i) :=
  mul_div_cancel₀ _ (by positivity)

theorem atEndpoint (x : ℝ) : ∃ u ∈ Set.Icc (0:ℝ) 1, u*x = max x 0 := by
  rcases le_total x 0 with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [max_eq_right h,zero_mul]⟩
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [max_eq_left h,one_mul]⟩

theorem atEnergy_half {D u : ℝ} (hd : 0 ≤ D) (hu : u ∈ Set.Icc (0:ℝ) 1) (L : ℝ) :
    atEnergy L D (1/2) u ≤ D * L^2 := by
  have h : 4*(u-1/2)^2 ≤ 1 := by
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  unfold atEnergy
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ D * L^2 by positivity)]

theorem atGrid_word {J : Type} {A B C : J → ℝ} {G : ℝ → Prop}
    {D E x y e t : ℝ} {L : ℕ}
    (hG : AtRound L e G) (he : 0 ≤ e) (hl : 0 < L)
    (hd : 0 ≤ D) (hf : 0 ≤ E) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∀ j, A j ∈ Set.Icc (0:ℝ) D) (hb : ∀ j, B j ∈ Set.Icc (0:ℝ) E)
    (h : ∀ u v, G u → G v → ∃ j, C j + u*(A j-x) + v*(B j-y) ≤ t) :
    ∃ f : Fin (L^2) → J,
      atAvg C f + max (atAvg A f-x) 0 + max (atAvg B f-y) 0 ≤
        t + (D+E)*(1+e)/(2*L) := by
  have hp : (0:ℝ) < L := by positivity
  have hn : 0 < L^2 := by positivity
  have hm : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨f,hf'⟩ := atGrid_path hG he hp hd hf hx hy ha hb h (L^2) _ _ hm hm
  obtain ⟨u,hu,hu'⟩ := atEndpoint (atAvg A f-x)
  obtain ⟨v,hv,hv'⟩ := atEndpoint (atAvg B f-y)
  have hh := hf' u v hu hv
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  rw [← atAvg_mul hn C f,← atAvg_mul hn A f,← atAvg_mul hn B f] at hh
  push_cast at hh
  refine ⟨f,?_⟩
  rw [← hu',← hv',← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(L:ℝ)^2 by positivity)
  linarith only [hh,atEnergy_half hd hu L,atEnergy_half hf hv L]

end QuantumCommon
