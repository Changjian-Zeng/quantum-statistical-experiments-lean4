import QuantumCommon.StripSourceTarget
import QuantumCommon.StripTargetValue
import QuantumCommon.StripRatio
import QuantumCommon.DriftLocal

noncomputable section
namespace QuantumCommon
open Real

theorem strip_inner_gaussian {m : ℕ} (j : Fin (m/2+1)) {w L γ z F G E U : ℝ}
    (hm : 0 < m) (hw : 0 < w) (hL : 0 ≤ L) (hγ : γ ≤ L)
    (hup : m*F ≤ U+E)
    (hlo : L*(((j.val:ℝ)/m-z)^2/w+|(j.val:ℝ)/m-z|^3) ≤ F-G) :
    (√((m:ℝ)/w^3))⁻¹ * exp (-U) ≤
      exp E * stripSignal m w G * sourceGaussian γ √((m:ℝ)*w) (m*z) j := by
  have hm' : (0:ℝ) < m := by positivity
  have hn := mul_le_mul_of_nonneg_left
    ((mul_le_mul hγ (le_add_of_nonneg_right (by positivity : 0 ≤ |(j.val:ℝ)/m-z|^3))
      (by positivity : 0 ≤ ((j.val:ℝ)/m-z)^2/w) hL).trans hlo) hm'.le
  rw [stripSignal,sourceGaussian,mul_left_comm (exp E),mul_assoc,← exp_add,
    ← exp_add,div_pow,Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,show -γ * (((j.val:ℝ)-m*z)^2/(m*w)) =
    -((m:ℝ)*(γ*(((j.val:ℝ)/m-z)^2/w))) by field_simp]
  linarith only [hn,hup]

theorem strip_inner_bound {p q x y u v ℓ a b r V : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ) :
    ∃ δ₁ M W P : ℝ, 0 < δ₁ ∧ 0 < M ∧ 1 ≤ W ∧ 1 ≤ P ∧
    ∀ {m : ℕ} {w t f δ L U γ : ℝ} {z : ℝ → ℝ → ℝ},
    0 < m → W ≤ w → P < m/w^3 → 0 ≤ L → γ ≤ L →
    driftFixed p q x y V r δ L U w z →
    stripZone V w (t/m) → stripZone V w (f/m) →
    bandMargin m p q x y t f (bandWidth a b ℓ w) →
    ∀ j : Fin (m/2+1), |(j.val:ℝ)/m-r| ≤ min δ₁ δ →
      bandTipValue m p q x y t f (bandWidth a b ℓ w) j ≤
        M*stripSignal m w (stripCost p q x y (z (t/m) (f/m)) (t/m) (f/m))*
          sourceGaussian γ √((m:ℝ)*w) (m*z (t/m) (f/m)) j := by
  subst V
  obtain ⟨δ₁,η,E,W,P,hδ,hη,_,hW,hP,ht⟩ :=
    strip_source_target hp hp' hq hq' hx hy hu htie
  obtain ⟨_,_,_,_,_,hℓ,ha,hb,_⟩ := htie
  obtain ⟨C,hC,hv⟩ := strip_target_value hx hy hu hη ha hb hℓ
  refine ⟨δ₁,C*exp E,W,P,hδ,by positivity,hW,hP,?_⟩
  intro m w t f δ L U γ z hm hw hs hL hγ hD ht₀ hf hM j hj
  have hw' := hW.trans hw
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hj
  obtain ⟨hi,hcost⟩ := ht j hm hw hs h₁ ht₀ hf (band_width ha hb hℓ hw').1 hM
  have hgauss := strip_inner_gaussian j hm (zero_lt_one.trans_le hw') hL hγ hcost
    (hD _ _ ht₀ hf _ h₂).1
  refine (hv hm hw' hM j hi).trans ?_
  rw [mul_assoc C,mul_assoc C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left hgauss hC.le

end QuantumCommon

