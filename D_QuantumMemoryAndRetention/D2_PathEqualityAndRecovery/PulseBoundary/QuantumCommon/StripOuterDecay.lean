import QuantumCommon.StripAbsorb
import QuantumCommon.StripOuterPlane

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}


theorem strip_outer_sq {z : ℝ} (k : Fin (m/2+1)) (hm : 0 < m)
    (hw : 1 ≤ w) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (((k.val:ℝ)-m*z)/√((m:ℝ)*w))^2 ≤ m := by
  have h₀ : 0 < (m:ℝ) := by positivity
  have h₁ : 0 < w := by linarith
  have hk : (k.val:ℝ) ≤ m := by exact_mod_cast (show k.val ≤ m by omega)
  rw [div_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  have h : |(k.val:ℝ)-m*z| ≤ m := by
    rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) k.val]
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  exact h'.trans (by nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (m:ℝ))])

def stripOuterFactor (d K E D : ℝ) :=
  ((1+1/(2*d))*(1+K/d))*(8/E)^4*exp D

set_option maxHeartbeats 1500000 in
theorem strip_outer_decay {d K E D z T e : ℝ} (k : Fin (m/2+1))
    (hm : 0 < m) (hd : 0 < d) (hK : 0 < K) (hE : 0 < E)
    (hw : 1 ≤ w) (hmw : w ≤ m) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hγ : 0 < γ) (hγ' : γ ≤ E/4) (he : e ≤ E/4) (hT : T ≤ D-E*m) :
    (1+1/(2*(d/w)))*(1+K*√m/(d/w))*exp T ≤
      stripOuterFactor d K E D * stripSignal m w e * sourceGaussian γ √((m:ℝ)*w) (m*z) k := by
  have hw' : 0 < w := by linarith
  have hm' : 0 < (m:ℝ) := by positivity
  have h := strip_outer_sq k hm hw hz hz'
  have he' : E*m/2+T ≤ D+(-m*e)+ -γ * (((k.val:ℝ)-m*z)/√((m:ℝ)*w))^2 := by
    linarith only [hT,mul_le_mul_of_nonneg_left h hγ.le,
      mul_le_mul_of_nonneg_right hγ' hm'.le,mul_le_mul_of_nonneg_right he hm'.le]
  let R := (1+1/(2*d))*(1+K/d)
  have hP : 0 < R := by unfold R;positivity
  have hS : 0 < √((m:ℝ)/w^3) := by positivity
  apply le_of_mul_le_mul_right _ hS
  rw [mul_right_comm _ (exp T)]
  apply (mul_le_mul_of_nonneg_right (strip_poly hd hK hw hmw) (exp_pos T).le).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (strip_poly_four hE hm') hP.le) (exp_pos T).le).trans
  rw [← mul_assoc, mul_assoc _ (exp _) (exp _), ← exp_add]
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he') (by positivity : 0 ≤ R*(8/E)^4)).trans
  rw [exp_add,exp_add]
  unfold stripOuterFactor stripSignal sourceGaussian
  unfold R
  exact le_of_eq (by field_simp)

end QuantumCommon
