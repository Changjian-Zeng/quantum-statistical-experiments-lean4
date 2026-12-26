import QuantumCommon.PowerLowerCore
import QuantumCommon.PowerFrameStack

/-! The three identity edges identify one common restriction on every
positive tensor power. The other two edge operators determine its rank. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {n k : ℕ}

private theorem power_common_action
    {K : Matrix (Fin n → Fin 12) (Fin n → Fin 12) ℂ} (hk : K.IsHermitian)
    (hc : ∀ i, K * tensorPowerMat (loopX i) n = tensorPowerMat (loopX i) n * K) :
    ∃ B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      (∀ i, ((3 : ℂ)^n) • (K * powerFrame n i) = powerFrame n i * B) ∧
      B * tensorPowerMat loopFlip n = tensorPowerMat loopFlip n * B ∧
      B * tensorPowerMat loopSign n = tensorPowerMat loopSign n * B := by
  let A := fun i => (powerFrame n i)ᴴ * K * powerFrame n i
  have hcom (i) : K * (powerFrame n i * (powerFrame n i)ᴴ) =
      (powerFrame n i * (powerFrame n i)ᴴ) * K := by
    have h := hc i
    rw [powerFrame_row, Matrix.mul_smul, Matrix.smul_mul] at h
    exact smul_right_injective _ (pow_ne_zero n (inv_ne_zero (by norm_num : (6 : ℂ) ≠ 0))) h
  have hr (i) : ((3 : ℂ)^n) • (K * powerFrame n i) = powerFrame n i * A i := by
    calc
      _ = (K * powerFrame n i) * ((powerFrame n i)ᴴ * powerFrame n i) := by
        rw [powerFrame_gram, ite_eq_left rfl, Matrix.mul_smul, Matrix.mul_one]
      _ = K * (powerFrame n i * (powerFrame n i)ᴴ) * powerFrame n i := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcom]; simp only [A, Matrix.mul_assoc]
  have hl (i) : ((3 : ℂ)^n) • ((powerFrame n i)ᴴ * K) = A i * (powerFrame n i)ᴴ := by
    have hb : (A i)ᴴ = A i := by
      simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, hk.eq, Matrix.mul_assoc]
    simpa [conjTranspose_mul, hk.eq, hb] using congrArg Matrix.conjTranspose (hr i)
  have hu (i j) (hn : i ≠ j) :
      A i * tensorPowerMat (loopU i j) n = tensorPowerMat (loopU i j) n * A j := by
    have hij : (powerFrame n i)ᴴ * powerFrame n j = tensorPowerMat (loopU i j) n := by
      rw [powerFrame_gram, ite_eq_right hn]
    rw [← hij, ← Matrix.mul_assoc, ← hl, Matrix.mul_assoc (powerFrame n i)ᴴ, ← hr,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have he (i) : A i = A 0 := by
    by_cases hi : i = 0
    · rw [hi]
    have hv : loopU i 0 = 1 := by fin_cases i <;> simp [loopU]
    simpa only [hv, tensorPowerMat_one, Matrix.mul_one, Matrix.one_mul] using hu i 0 hi
  refine ⟨A 0, fun i => ?_, ?_, ?_⟩
  · rw [hr, he i]
  · simpa only [he 1, he 2, show loopU 1 2 = loopFlip by simp [loopU]] using
      hu 1 2 (by decide)
  · simpa only [he 1, he 3, show loopU 1 3 = loopSign by simp [loopU]] using
      hu 1 3 (by decide)

theorem power_lower_of
    (hi : ∀ x : Fin 4 → (Fin n → Fin 2) → ℂ, (∑ i, powerFrame n i *ᵥ x i) = 0 →
      ∀ i, x i = 0)
    (h : ViaMemory k (fun i => tensorPowerMat (loopX i) n)
      (fun i => tensorPowerMat (loopX i) n)) : (if Even n then 4 else 8) ≤ k := by
  obtain ⟨r, K, hs, hr, hh, _, hc⟩ :=
    memory_projections _ (fun i => tensorPowerMat_posSemidef (loopX_psd i) n) h
  have hn3 := pow_ne_zero n (by norm_num : (3 : ℂ) ≠ 0)
  have hne : powerFrame n 0 ≠ 0 := by
    intro hz
    have he := powerFrame_gram n 0 0
    rw [hz, Matrix.mul_zero, ite_eq_left rfl] at he
    exact smul_ne_zero hn3 one_ne_zero he.symm
  obtain ⟨j, hj⟩ : ∃ j, K j * powerFrame n 0 ≠ 0 := by
    by_contra! hz
    apply hne
    calc
      _ = (∑ j, K j) * powerFrame n 0 := by rw [hs, Matrix.one_mul]
      _ = 0 := by rw [Matrix.sum_mul]; exact Finset.sum_eq_zero fun j _ => hz j
  obtain ⟨B, hb, hf, hz⟩ := power_common_action (hh j) (hc j)
  have hn : B ≠ 0 := by
    intro hzero
    have he := hb 0
    rw [hzero, Matrix.mul_zero] at he
    exact smul_ne_zero hn3 hj he
  apply le_trans _ ((power_branch_rank hi hb).trans (hr j))
  split
  · have := power_branch_nonzero hn
    omega
  · rename_i hodd
    have := power_branch_odd hn (powerFlip_square n) (powerSign_square n)
      (power_flip_sign_odd (Nat.not_even_iff_odd.mp hodd)) hf hz
    omega

theorem power_lower (hn : 0 < n)
    (h : ViaMemory k (fun i => tensorPowerMat (loopX i) n)
      (fun i => tensorPowerMat (loopX i) n)) : (if Even n then 4 else 8) ≤ k :=
  power_lower_of (powerFrame_independent hn) h

end QuantumCommon
