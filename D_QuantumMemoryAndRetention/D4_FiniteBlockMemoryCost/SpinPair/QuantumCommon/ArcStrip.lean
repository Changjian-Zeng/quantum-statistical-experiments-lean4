import QuantumCommon.ArcPhase

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_strip {n w Z D δ : ℝ} (hn : 0 < n) (hw : 1 ≤ w)
    (hS : 1 ≤ n/w^3) (hZ : |Z-n*r| ≤ D*n/w)
    (hd : (D+1)/w ≤ δ) (hl : 2*δ ≤ r) (hr : 2*δ ≤ 1/2-r) (hδ : 0 < δ) :
    √(n*w) ≤ Z ∧ Z+√(n*w) ≤ n/2 ∧
    ∀ x : ℝ, |x-Z| ≤ √(n*w) →
      δ ≤ x/n ∧ x/n ≤ 1/2-δ ∧ |x/n-r| ≤ (D+1)/w := by
  have hw' : 0 < w := by linarith
  have hs : w^3 ≤ n := by linarith [(le_div_iff₀ (pow_pos hw' 3)).mp hS]
  have hB : √(n*w) ≤ n/w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),div_pow,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs hn.le]
  have hh : D*n/w+n/w ≤ δ*n := by
    rw [show D*n/w+n/w=(D+1)/w*n by ring]
    exact mul_le_mul_of_nonneg_right hd hn.le
  have h₁ := mul_le_mul_of_nonneg_right hl hn.le
  have h₂ := mul_le_mul_of_nonneg_right hr hn.le
  obtain ⟨h₃,h₄⟩ := abs_le.mp hZ
  refine ⟨by linarith [mul_pos hδ hn],by linarith [mul_pos hδ hn],?_⟩
  intro x hx
  have ht : |x/n-r| ≤ (D+1)/w := by
    rw [show x/n-r=(x-n*r)/n by field_simp,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    obtain ⟨h₅,h₆⟩ := abs_le.mp hx
    rw [show (D+1)/w*n=D*n/w+n/w by ring]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨h₅,h₆⟩ := abs_le.mp (ht.trans hd)
  exact ⟨by linarith,by linarith,ht⟩

theorem arc_scale {n w : ℝ} (hn : 0 < n) (hw : 1 ≤ w) :
    n/w^3 ≤ n*(1/w^2) := by
  rw [show n/w^3=n*(1/w^3) by ring]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ hw (by decide : 2 ≤ 3))) hn.le

end QuantumCommon
