import QuantumCommon.AtRead
import QuantumCommon.AtForwardBound

/-! Equally weighted projections with one common angle. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2400000

variable {I : Type} [Fintype I] [DecidableEq I]
  {Z S : Fin 2 → Sq I} {a t : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem atForward_tensor_smul (c : ℂ) (A : Sq I) (n : ℕ) :
    tensorPowerMat (c • A) n = c^n • tensorPowerMat A n := by
  ext x y : 1
  simp only [tensorPowerMat_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq I] in
theorem atForward_flat_tags (hZ : ∀ i, IsQuantumState (Z i))
    (ha : 0 < a) (hs : ∀ i, (S i).IsHermitian) (hd : ∀ i, S i*S i = S i)
    (hflat : ∀ i, Z i = (a:ℂ) • S i) (ht : 0 < t)
    (hp : S 0*S 1*S 0 = ((t^2:ℝ):ℂ) • S 0) :
    AtAngleTags Z S (fun i _ => S i) (fun _ : Fin 1 => S 0) (fun _ _ => a) (fun _ => t) ∧
      (S 0).trace.re * a = 1 := by
  have he : S 0 ≠ 0 := by
    intro h
    have h0 := (hZ 0).2
    rw [hflat 0,h,smul_zero,trace_zero] at h0
    exact zero_ne_one h0
  refine ⟨⟨hs,hd,?_,?_,fun _ _ => le_rfl,?_,?_,fun _ _ => ha,fun i _ => (hflat i).symm.le⟩,?_⟩
  · intro i
    rw [hflat,Matrix.mul_smul,hd]
  · intro _
    exact ⟨hs 0,hd 0,hs 1,hd 1,hs 0,hd 0,he,ht,by rw [hp, Matrix.smul_mul,hd]⟩
  · intro i _
    rw [hflat, Matrix.mul_smul,hd]
  · rw [Fintype.sum_unique, atAngleU, smul_inv_smul₀ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0)]
  · have h := (hZ 0).2
    rw [hflat, trace_smul, smul_eq_mul] at h
    have e := congrArg Complex.re h
    rw [Complex.re_ofReal_mul, Complex.one_re,mul_comm] at e
    exact e

/-- The same angle powers and a single tag certify all lengths. Neither a
    rank-one assumption nor commutation of the two projections is used. -/
theorem atForward_flat (hZ : ∀ i, IsQuantumState (Z i))
    (ha : 0 < a) (hs : ∀ i, (S i).IsHermitian) (hd : ∀ i, S i*S i = S i)
    (hflat : ∀ i, Z i = (a:ℂ) • S i) (ht : 0 < t)
    (hp : S 0*S 1*S 0 = ((t^2:ℝ):ℂ) • S 0) :
    AtRead Z (fun _ _ => -2*log t) := by
  intro n _
  have hh (i : Fin 2) : (fcBlock S n i).IsHermitian := by
    rw [Matrix.IsHermitian,fcBlock,tensorPowerMat_conjTranspose,(hs i).eq]
  have he (i : Fin 2) : fcBlock S n i * fcBlock S n i = fcBlock S n i := by
    rw [fcBlock,tensorPowerMat_mul,hd]
  have hf (i : Fin 2) : fcBlock Z n i = ((a^n:ℝ):ℂ) • fcBlock S n i := by
    rw [fcBlock,fcBlock,hflat,atForward_tensor_smul,Complex.ofReal_pow]
  have hc : fcBlock S n 0 * fcBlock S n 1 * fcBlock S n 0 =
      (((t^n)^2:ℝ):ℂ) • fcBlock S n 0 := by
    simp only [fcBlock, tensorPowerMat_mul, hp, atForward_tensor_smul,
      Complex.ofReal_pow, ← pow_mul, Nat.mul_comm 2 n]
  obtain ⟨h,htr⟩ := atForward_flat_tags (fcBlock_state hZ n) (pow_pos ha n)
    hh he hf (pow_pos ht n) hc
  refine ⟨Fin 1,inferInstance,inferInstance,_,_,_,_,_,h,?_,?_⟩
  · rw [Fintype.card_fin]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro u v _ _
    have eq : atScore ((fcBlock S n 0).trace.re * a^n)
        ((fcBlock S n 0).trace.re * a^n) (t^n) u v = n * (-2 * log t) := by
      rw [atScore,htr,log_one,log_pow]
      ring
    refine ⟨fun _ => eq.ge, 0, ?_⟩
    simp only [Fintype.card_fin, Nat.cast_one, log_one, mul_zero,add_zero]
    exact eq.le

end QuantumCommon
