import QuantumCommon.ArcRegion
import QuantumCommon.ArcFinite

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_width_bound {δ A B K M R n h w e z : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hn : 0 < n) (hw : 0 < w) (hh : δ*n ≤ h)
    (hz : |z| ≤ R/w) (hm : M ≤ δ*(√A)^3*(n/w^3))
    (he : A*(1/w^2+z^2) ≤ e) (he' : e ≤ B*(1/w^2+z^2)) :
    0 < e ∧ M ≤ h*(√e)^3 ∧ K*w*√e ≤ K*√(B*(1+R^2)) := by
  have he₀ : 0 < e := lt_of_lt_of_le (by positivity) he
  have h₁ : √A/w ≤ √e := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [div_pow,sq_sqrt he₀.le,sq_sqrt hA.le]
    linarith only [he,mul_nonneg hA.le (sq_nonneg z),
      show A*(1/w^2)=A/w^2 by ring]
  have h₂ : w*√e ≤ √(B*(1+R^2)) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt he₀.le,sq_sqrt (by positivity : 0 ≤ B*(1+R^2))]
    have hz' := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hw).mp hz) 2
    rw [mul_pow,sq_abs] at hz'
    have hu := mul_le_mul_of_nonneg_left he' (sq_nonneg w)
    have hd : w^2*(B*(1/w^2+z^2))=B*(1+z^2*w^2) := by field_simp
    rw [hd] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
  refine ⟨he₀,hm.trans ?_,?_⟩
  · rw [show δ*(√A)^3*(n/w^3)=δ*n*(√A/w)^3 by ring]
    exact mul_le_mul hh (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
      ((mul_pos hδ hn).le.trans hh)
  · rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₂ hK.le

theorem arc_width_near {ε w R z : ℝ} (hw : 1 ≤ w)
    (hz : |z| ≤ R/w) (he : 2*(1+R) < ε*w) :
    2*(1/w^2+|z|)<ε := by
  have hw' : 0 < w := by linarith
  have h₁ : 1/w^2 ≤ 1/w := one_div_le_one_div_of_le hw' (by nlinarith)
  calc
    _ ≤ 2*(1/w+R/w) := by linarith
    _ = 2*(1+R)/w := by ring
    _ < _ := (div_lt_iff₀ hw').mpr he

end QuantumCommon
