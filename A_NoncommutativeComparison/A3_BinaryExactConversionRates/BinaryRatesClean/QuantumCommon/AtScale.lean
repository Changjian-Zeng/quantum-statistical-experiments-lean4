import QuantumCommon.AtChoose
noncomputable section
namespace QuantumCommon
open Real Finset
set_option maxHeartbeats 1400000


def atScale (p r : ℝ) := -log r / p

theorem atScale_zero {p r : ℝ} (hp : 0 < p) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    0 ≤ atScale p r :=
  div_nonneg (neg_nonneg.mpr (log_nonpos hr.1.le hr.2)) hp.le

theorem atScale_exp {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    exp (-p*atScale p r) = r := by
  unfold atScale
  rw [neg_mul,mul_div_cancel₀ _ hp.ne',neg_neg,exp_log hr]

theorem atScale_cos {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    exp (-p*(2*atScale p r)/2) = r := by
  rw [show -p*(2*atScale p r)/2 = -p*atScale p r by ring,atScale_exp hp hr]

theorem atScale_ray {t : ℝ} (ht : 0 < t) (m : ℕ) :
    exp (-(m:ℝ)*(-2*log t)/2) = t^m := by
  rw [show -(m:ℝ)*(-2*log t)/2 = m*log t by ring,Real.exp_nat_mul,exp_log ht]

theorem atMesh_choose {J : Type} {a b c : J → ℝ} {D E x y w δ p γ K : ℝ} {L : ℕ}
    (hl : 0 < L) (hd : 0 ≤ D) (he : 0 ≤ E) (hp : 0 < p) (hk : 0 < K)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) (hw : 0 < w)
    (ha : ∀ j, a j ∈ Set.Ioc (0:ℝ) 1) (hb : ∀ j, b j ∈ Set.Ioc (0:ℝ) 1)
    (hc : ∀ j, 0 < c j)
    (h₀ : ∀ j, atScale p (a j) ≤ D) (h₁ : ∀ j, atScale p (b j) ≤ E)
    (h : let M := p*↑(L^2:ℕ)
         ∀ u v, AtMesh L u → AtMesh L v → ∃ j,
           2*atScale p (c j) + u*(atScale p (a j)-atScale M x) +
            v*(atScale p (b j)-atScale M y) ≤ 2*atScale M w+δ)
    (hcost : δ+(D+E)/L+2*log K/(p*↑(L^2:ℕ)) ≤ γ) :
    ∃ f : Fin (L^2) → J, let M := p*↑(L^2:ℕ)
      exp (-M*γ/2)*K*w ≤
        sqrt (jdTagShare (x/K) ((∏ i, a (f i))/K)) *
        sqrt (jdTagShare (y/K) ((∏ i, b (f i))/K)) * ∏ i, c (f i) := by
  have hm : 0 < p*↑(L^2:ℕ) := by positivity
  obtain ⟨f,hf⟩ := atGrid_choose (A := fun j => atScale p (a j))
    (B := fun j => atScale p (b j)) (C := fun j => 2*atScale p (c j))
    (atMesh_round hl) zero_le_one hl hd he (atScale_zero hm hx) (atScale_zero hm hy)
    (fun j => ⟨atScale_zero hp (ha j),h₀ j⟩)
    (fun j => ⟨atScale_zero hp (hb j),h₁ j⟩) h hp hk (γ := γ)
    (by rwa [show (D+E)*(1+1)/(2*(L:ℝ)) = (D+E)/L by ring])
  refine ⟨f,?_⟩
  simp only [atScale_exp hm hx.1,atScale_exp hm hy.1,atScale_cos hm hw,
    fun j => atScale_exp hp (ha j).1,fun j => atScale_exp hp (hb j).1,
    fun j => atScale_cos hp (hc j)] at hf
  exact hf

end QuantumCommon
