import QuantumCommon.StripOuterDecay
import QuantumCommon.StripTargetTilt
import QuantumCommon.StripTargetRaw

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}

variable {u v ρ δ L U W P : ℝ} {z : ℝ → ℝ → ℝ}


theorem strip_outer_bound
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ)
    (hδ : 0 < δ) :
    ∃ M γ₀ W : ℝ, 0 < M ∧ 0 < γ₀ ∧ 1 ≤ W ∧
      ∀ {m : ℕ} {w t f e z γ : ℝ}, 0 < m → W ≤ w → 1 < m/w^3 →
      0 < γ → γ ≤ γ₀ → e ≤ C/w^3 → 0 ≤ z → z ≤ 1 →
      stripZone V w (t/m) → stripZone V w (f/m) →
      bandMargin m p q x y t f (bandWidth a b ℓ w) → ∀ k : Fin (m/2+1),
      δ ≤ |(k.val:ℝ)/m-r| →
      bandTipValue m p q x y t f (bandWidth a b ℓ w) k ≤
        M*stripSignal m w e*sourceGaussian γ √((m:ℝ)*w) (m*z) k := by
  have htie' := htie
  obtain ⟨_,_,_,_,_,hℓ,ha,hb,_⟩ := htie'
  have hε : 0 < stripLossBase a b δ := by unfold stripLossBase; positivity
  obtain ⟨μ,hμ,hg⟩ := strip_band_gate_exists hx hy hu hℓ hε
  obtain ⟨K,hK,hraw⟩ := strip_target_raw
  let d := √((a+b)/(4*max ℓ 1))
  let D := μ*((a+b)*log (√(π/8)/√(r/4)))
  let E := μ*stripLossBase a b δ
  have hd : 0 < d := by unfold d; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨stripOuterFactor d K E D,E/4,max 1 (4*C/E),
    by unfold stripOuterFactor; positivity,by positivity,le_max_left _ _,?_⟩
  intro m w t f e z γ hm hw hmw hγ hγ' he hz hz' ht hf hb'
  obtain ⟨hw,h₀⟩ := max_le_iff.mp hw
  have hw' : 0 < w := by linarith
  have hm' : 0 < (m:ℝ) := by positivity
  have hw₃ : w ≤ w^3 := by simpa using pow_le_pow_right₀ hw (by decide : 1 ≤ 3)
  have h₁ : w ≤ m := hw₃.trans (by linarith [(lt_div_iff₀ (by positivity)).mp hmw])
  have h₂ : e ≤ E/4 := he.trans (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_le_iff₀ hE).mp h₀,mul_le_mul_of_nonneg_left hw₃ hE.le])
  have hh : ∀ u, stripZone V w (u/m) → u ≤ m*V := by
    intro u hu'
    rw [mul_comm,← div_le_iff₀ hm']
    linarith [hu'.1,show (0:ℝ)≤1/w^2/4 by positivity]
  intro k hk
  apply (hraw hx hy hu hℓ hμ (div_pos hd hw') hg hb' k).trans
  exact strip_outer_decay k hm hd hK hE hw h₁ hz hz' hγ hγ' h₂
    (strip_outer_plane k hp hp' hq hq' htie hV hm hμ hδ (hh t ht) (hh f hf) hk)

end QuantumCommon
