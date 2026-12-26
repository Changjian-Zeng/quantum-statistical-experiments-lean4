import QuantumCommon.DriftStrip

noncomputable section
namespace QuantumCommon

theorem drift_local_shape {p q c s u v a b ℓ V r R : ℝ}
    {G D H P Q : ℝ → ℝ → ℝ → ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) (hV : V = bandLevel p q s a b r ℓ)
    (hR : 0 < R) (hG : driftExtension p q c s V r R G)
    (hS : DriftSmooth G D H P Q V r R) :
    ∃ ρ δ L U C W : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < L ∧ 0 < U ∧ 0 < C ∧ 1 ≤ W ∧
    ∃ z : ℝ → ℝ → ℝ, driftLipschitz V ρ C z ∧ z V V = r ∧
      ∀ w : ℝ, W ≤ w → driftFixed p q c s V r δ L U w z := by
  obtain ⟨ε,l,U,hε,he,hl,hU,hsand⟩ := hG.sandwich hp hp' hq hq' hc hs huv h hV hR
  have hsmall : ε/2 ≤ R := by linarith
  obtain ⟨δ,μ,M,N,hδ,hd,hμ,hM,hN,hmodel⟩ := (hS.shrink hsmall).model
    (by positivity) hl (fun v hv => hsand.base hε (by linarith only [hε,hv]))
  obtain ⟨ρ,L,U',C,W,hρ,hL,hU',hC,hW,hsol⟩ :=
    hmodel.strip hG hsand he hd hl hU hδ hμ hM hN
  exact ⟨ρ,δ,L,U',C,W,hρ,hδ,hL,hU',hC,hW,hsol⟩

end QuantumCommon
