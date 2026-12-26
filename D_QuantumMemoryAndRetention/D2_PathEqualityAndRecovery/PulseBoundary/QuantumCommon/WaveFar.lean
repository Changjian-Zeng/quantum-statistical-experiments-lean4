import QuantumCommon.WaveWeighted

/-! A perturbation bound using the old second vector and the new first vector. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder

variable {I F : Type} [Fintype I] [Fintype F]

theorem wave_real_le (x y : F → ℂ) : waveReal x y ≤ waveNorm x * waveNorm y := by
  classical
  refine Complex.re_le_norm _ |>.trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (waveNorm_nonneg _) (waveNorm_nonneg _))
  rw [mul_pow, waveNorm_inner, waveNorm_inner, mul_comm]
  have h := psd_cauchy_schwarz (Matrix.PosSemidef.one (n := F) (R := ℂ)) y x
  simpa only [Matrix.one_mulVec] using h

theorem wave_real_sum (u v : I → F → ℂ) {A B : ℝ}
    (ha : ∑ i, waveNorm (u i)^2 ≤ A^2) (hb : ∑ i, waveNorm (v i)^2 ≤ B^2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ i, waveReal (u i) (v i) ≤ A*B := by
  simpa only [one_mul] using wave_weighted u v (fun _ => 1) (fun _ => zero_le_one)
    zero_le_one (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hb) hA hB
    (fun i => by simpa only [one_mul] using wave_real_le (u i) (v i))

theorem wave_far (u v u' v' : I → F → ℂ) {E H : ℝ} (he : 0 ≤ E) (hh : 0 ≤ H)
    (hu : ∑ i, waveNorm (u i - u' i)^2 ≤ E^2)
    (hv : ∑ i, waveNorm (v i - v' i)^2 ≤ E^2)
    (hn : ∑ i, waveNorm (u' i)^2 ≤ H^2)
    (hm : ∑ i, waveNorm (v i)^2 ≤ H^2) :
    ∑ i, (waveReal (u i) (v i) - waveReal (u' i) (v' i)) ≤ 2*E*H := by
  have h₁ := wave_real_sum (fun i => u i - u' i) v hu hm he hh
  have h₂ := wave_real_sum u' (fun i => v i - v' i) hn hv hh he
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [waveReal, star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
  exact le_of_eq (by ring)

end QuantumCommon
