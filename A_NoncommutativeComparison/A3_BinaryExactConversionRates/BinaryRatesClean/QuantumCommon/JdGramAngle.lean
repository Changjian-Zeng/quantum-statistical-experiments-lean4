import QuantumCommon.JdGramPair

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

theorem jdGram_scalar {ρ ξ u v d e c : ℝ} (hρ : 0 ≤ ρ)
    (hξ : ξ ^ 2 ≤ (1-ρ) / (3+ρ))
    (hd : (1-ξ^2)*u^2 ≤ d) (he : (1-ξ^2)*v^2 ≤ e)
    (hc : -( (ρ+ξ^2)*u*v ) ≤ c) :
    0 ≤ d + ((1+ρ)/2)⁻¹*c + (((1+ρ)/2)⁻¹*c + e) := by
  have ht : 0 < (1+ρ)/2 := by linarith
  have hb : ρ + ξ^2 ≤ (1+ρ)/2 * (1-ξ^2) := by
    linarith [(le_div_iff₀ (show 0 < 3+ρ by linarith)).mp hξ]
  have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ u^2+v^2 by positivity)
  have h₂ := mul_nonneg (show 0 ≤ ρ+ξ^2 by positivity) (sq_nonneg (u-v))
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add hd he) ht.le
  have h₄ : -(d+e) ≤ 2*c / ((1+ρ)/2) := (le_div_iff₀ ht).mpr (by linarith)
  rw [div_eq_mul_inv] at h₄
  linarith

variable {δ : Fin 2 → Type} [∀ i, Fintype (δ i)]

theorem jdGram_angle {G : Sq (Σ i, δ i)} {ρ ξ : ℝ}
    (h : G.IsHermitian) (hρ : 0 ≤ ρ) (hξ : ξ ^ 2 ≤ (1-ρ) / (3+ρ))
    (u : (i : Fin 2) → (δ i → ℂ) → ℝ)
    (hd : ∀ i x, (1-ξ^2)*(u i x)^2 ≤ (star x ⬝ᵥ (jdGramPart G i i *ᵥ x)).re)
    (hc : ∀ x y, ‖star x ⬝ᵥ (jdGramPart G 0 1 *ᵥ y)‖ ≤ (ρ+ξ^2)*u 0 x*u 1 y) :
    (jdGramScaled ((1+ρ)/2) G).PosSemidef := by
  have hh := jdGram_herm h ((1+ρ)/2)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun v =>
    Complex.nonneg_iff.mpr ⟨?_, (hh.im_star_dotProduct_mulVec_self v).symm⟩⟩
  rw [jdGram_quad]
  simp only [Fin.sum_univ_two, ite_true, zero_ne_one, one_ne_zero, ite_false,
    Complex.ofReal_one, one_mul, Complex.add_re, Complex.re_ofReal_mul, jdGram_cross h]
  apply jdGram_scalar hρ hξ (hd 0 _) (hd 1 _)
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (hc _ _))).1

end QuantumCommon
