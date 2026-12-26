import QuantumCommon.DriftDifferential

noncomputable section
namespace QuantumCommon

theorem drift_smooth_shape {p q c s u v a b ℓ V r R : ℝ}
    {G : ℝ × ℝ × ℝ → ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) (hV : V = bandLevel p q s a b r ℓ)
    (hR : 0 < R) (hG : driftExtension p q c s V r R (fun t f z => G (t,f,z)))
    (hC : ContDiffAt ℝ 2 G (V,V,r)) :
    ∃ ρ δ L U C W : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < L ∧ 0 < U ∧ 0 < C ∧ 1 ≤ W ∧
    ∃ z : ℝ → ℝ → ℝ, driftLipschitz V ρ C z ∧ z V V = r ∧
      ∀ w : ℝ, W ≤ w → driftFixed p q c s V r δ L U w z := by
  obtain ⟨ε,hε,he,D,H,P,Q,hsmooth⟩ := drift_smooth_of_twice hR hC
  have hext : driftExtension p q c s V r ε (fun t f z => G (t,f,z)) :=
    fun d z t f hd hz => hG d z t f hd (hz.trans_le he)
  exact drift_local_shape hp hp' hq hq' hc hs huv h hV hε hext hsmooth

end QuantumCommon
