import SpectralReturn.Obstruction

noncomputable section
namespace SpectralReturn
open Real Matrix QuantumCommon FlagCriteria.Radius Filter Topology
set_option maxHeartbeats 1200000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def pairWeight (u v : Spec I) (i j : I) : ℝ := wt u v i j / mass u v
def pairMean (u v : Spec I) : ℝ := ∑ i, ∑ j, pairWeight u v i j * posn u v i j
def pairVariance (u v : Spec I) : ℝ :=
  ∑ i, ∑ j, pairWeight u v i j * (posn u v i j - pairMean u v)^2

theorem pair_weight_nonneg (u v : Spec I) (i j : I) : 0 ≤ pairWeight u v i j :=
  div_nonneg (wt_nn u v i j)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => wt_nn u v _ _)

theorem pair_weight_sum {u v : Spec I} (hm : 0 < mass u v) :
    ∑ i, ∑ j, pairWeight u v i j = 1 := by
  simp only [pairWeight,← Finset.sum_div]
  exact div_self hm.ne'

theorem displaced.variance {r : ℕ} {K : Register r} {p t : ℝ} (h : displaced K p t)
    (hk : PairwiseAux K) (u v : Spec (Fin r)) (hu : u.op = K 0) (hv : v.op = K 1) :
    p * t^2 ≤ pairVariance u v := by
  have hm := mass_pos u v (by rw [hu]; exact hk.2.1 0)
    (by rw [hv]; exact hk.2.1 1) (by rw [hu,hv]; exact hk.2.2 0 1)
  simp only [pairVariance,pairWeight,div_mul_eq_mul_div,← Finset.sum_div]
  exact (le_div_iff₀ hm).mpr ((h u v hu hv).2.1 (pairMean u v))

variable {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {d : ℕ} {a : ℝ}

theorem barrier.variance (h : barrier X Y d a) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (K : Register r),
      available X Y d n K → ∀ u v : Spec (Fin r), u.op = K 0 → v.op = K 1 →
        p*a^2*(n:ℝ) ≤ pairVariance u v := by
  obtain ⟨p,hp,ev⟩ := h
  refine ⟨p,hp,?_⟩
  filter_upwards [ev] with n hn
  intro r K hf u v hu hv
  have hvar := (hn r K hf).1.variance hf.1 u v hu hv
  rwa [mul_pow,sq_sqrt (Nat.cast_nonneg n),← mul_assoc] at hvar

theorem barrier.diameter (h : barrier X Y d a) (ha : 0 < a) (r : ℕ → ℕ)
    (K : ∀ n, Register (r n)) (hk : ∀ n, PairwiseAux (K n))
    (u v : ∀ n, Spec (Fin (r n))) (hu : ∀ n, (u n).op = K n 0) (hv : ∀ n, (v n).op = K n 1)
    (B : ℕ → ℝ) (_hB : ∀ n, 0 ≤ B n)
    (hlim : Tendsto (fun n => B n / √(n:ℝ)) atTop (𝓝 0))
    (hspan : ∀ n i j k l, 0 < wt (u n) (v n) i j → 0 < wt (u n) (v n) k l →
      |posn (u n) (v n) i j - posn (u n) (v n) k l| ≤ B n) :
    ∀ᶠ n in atTop, ¬ fixedBlocks X Y (K n) n (n-d) := by
  obtain ⟨p,_,ev⟩ := h
  filter_upwards [ev,eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds (show 0 < 2*a by
    positivity))] with n hn hn' hs
  intro hf
  obtain ⟨i,j,k,l,hij,hkl,hfar⟩ :=
    ((hn (r n) (K n) ⟨hk n,hf⟩).1 (u n) (v n) (hu n) (hv n)).2.2
  have hsmall := (div_lt_iff₀ (show 0 < √(n:ℝ) by positivity)).mp hs
  rw [mul_assoc] at hsmall
  exact hfar.not_ge ((le_abs_self _).trans ((hspan n i j k l hij hkl).trans hsmall.le))

end SpectralReturn
