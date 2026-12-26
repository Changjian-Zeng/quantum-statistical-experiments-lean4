import QuantumCommon.ScaleBlock

/-! Propagate an order witness on a rational ray to all lattice
points below it, including output block size zero. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder
variable {I : Type} [Fintype I] {B W : Sq I}
    {x y : ℝ} {n m i j : ℕ}

theorem scale_power_le (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : 0 < y)
    (he : x^n = y^m) (hm : 0 < m) (hij : n*j ≤ m*i) : x^i ≤ y^j := by
  have e : (x^i)^m ≤ (y^j)^m := by
    calc
      _ = x^(m*i) := by rw [mul_comm m i,pow_mul]
      _ ≤ x^(n*j) := pow_le_pow_of_le_one hx.1.le hx.2 hij
      _ = (y^j)^m := by rw [pow_mul,he,← pow_mul,mul_comm m j,pow_mul]
  exact le_of_not_gt fun h => (pow_lt_pow_left₀ h (pow_pos hy j).le hm.ne').not_ge e

theorem scale_power (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : 0 < y)
    (hw : W.PosSemidef) (h : (B - (y:ℂ) • W).PosSemidef)
    (he : x^n = y^m) (hm : 0 < m) (hij : n*j ≤ m*i) :
    (tpow B j - ((x^i:ℝ):ℂ) • tpow W j).PosSemidef := by
  have h₀ : (B - tiltRow W (log y)).PosSemidef := by rwa [tiltRow,exp_log hy]
  have h₁ := tpow_mono (tiltRow_psd hw _) h₀ j
  rw [tiltRow_tpow,tiltRow,exp_nat_mul,exp_log hy] at h₁
  have hn : (0:ℂ) ≤ ((y^j:ℝ):ℂ) - ((x^i:ℝ):ℂ) :=
    sub_nonneg.mpr (by exact_mod_cast scale_power_le hx hy he hm hij)
  have h₂ := h₁.add ((tpow_psd hw j).smul hn)
  rwa [sub_smul,sub_add_sub_cancel] at h₂

end QuantumCommon
