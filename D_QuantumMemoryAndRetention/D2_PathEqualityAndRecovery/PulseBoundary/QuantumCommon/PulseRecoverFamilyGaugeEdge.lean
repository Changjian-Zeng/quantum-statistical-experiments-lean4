import QuantumCommon.PulseRecoverFamilyRate
import QuantumCommon.PulseRecoverFamilyRight

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]

variable {H : Matrix ι ι ℂ} {L : Matrix κ κ ℂ} {D : Matrix τ τ ℂ} {z : ℂ}

theorem pulse_gauge_image (hh : star H = H) (hd : star D = D)
    (A : Matrix ι ι ℂ) (C : Matrix τ τ ℂ) (hz : z.re = 1) :
    (pulseNormalize H A z ⊗ₖ pulseNormalize D C z) * (pulseState H ⊗ₖ pulseState D) *
      (pulseNormalize H A z ⊗ₖ pulseNormalize D C z)ᴴ =
    (trace (exp H))⁻¹ • ((trace (exp D))⁻¹ • ((A * Aᴴ) ⊗ₖ (C * Cᴴ))) := by
  rw [pulse_recover_normalize hh _ _ _ hz]
  have he := pulse_normalize_state hd C z.im
  rw [show 1 + (z.im:ℂ) * Complex.I = z by apply Complex.ext <;> simp [hz]] at he
  dsimp only at he
  rw [he]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [mul_left_comm]

variable [Nonempty ι] [Nonempty κ] [Nonempty τ]
    (K : CPTPMap (ι × τ) (κ × τ))

omit [Nonempty ι] [Nonempty κ] in
theorem pulse_gauge_scale (hd : star D = D)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (C : Matrix τ τ ℂ)
    (hk : K.apply ((A * Aᴴ) ⊗ₖ (C * Cᴴ)) ≤ (B * Bᴴ) ⊗ₖ (C * Cᴴ)) :
    K.apply ((trace (exp D))⁻¹ • ((A * Aᴴ) ⊗ₖ (C * Cᴴ))) ≤
        (trace (exp D))⁻¹ • ((B * Bᴴ) ⊗ₖ (C * Cᴴ)) ∧
    ((trace (exp D))⁻¹ • ((B * Bᴴ) ⊗ₖ (C * Cᴴ))).PosSemidef := by
  have hw := (pulse_recover_weight hd hd le_rfl).1
  rw [K.apply_smul]
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hk)).smul hw
  exact ⟨by simpa only [smul_sub,sub_nonneg] using hp.nonneg,
    ((Matrix.posSemidef_self_mul_conjTranspose B).kronecker
      (Matrix.posSemidef_self_mul_conjTranspose C)).smul hw⟩

theorem pulse_gauge_order (hh : star H = H) (hl : star L = L)
    (hd : star D = D) (ho : pulseRate H ≤ pulseRate L)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (C : Matrix τ τ ℂ) (hz : z.re = 1)
    (hk : K.apply ((A * Aᴴ) ⊗ₖ (C * Cᴴ)) ≤ (B * Bᴴ) ⊗ₖ (C * Cᴴ)) :
    K.apply ((pulseNormalize H A z ⊗ₖ pulseNormalize D C z) * (pulseState H ⊗ₖ pulseState D) *
      (pulseNormalize H A z ⊗ₖ pulseNormalize D C z)ᴴ) ≤
    (pulseNormalize L B z ⊗ₖ pulseNormalize D C z) * (pulseState L ⊗ₖ pulseState D) *
      (pulseNormalize L B z ⊗ₖ pulseNormalize D C z)ᴴ := by
  obtain ⟨hs,hq⟩ := pulse_gauge_scale K hd A B C hk
  exact pulse_aux_order K _ _ hh hl ho
    (pulse_gauge_image hh hd A C hz) (pulse_gauge_image hl hd B C hz) hs hq

omit [Nonempty ι] [Nonempty κ] in
theorem pulse_gauge_transfer (hd : star D = D)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (C : Matrix τ τ ℂ) (hz : z.re = 1)
    (hk : K.apply ((A * Aᴴ) ⊗ₖ (C * Cᴴ)) ≤ (B * Bᴴ) ⊗ₖ (C * Cᴴ)) :
    K.apply ((A * Aᴴ) ⊗ₖ (pulseNormalize D C z * pulseState D * (pulseNormalize D C z)ᴴ)) ≤
      (B * Bᴴ) ⊗ₖ (pulseNormalize D C z * pulseState D * (pulseNormalize D C z)ᴴ) := by
  have he := pulse_normalize_state hd C z.im
  rw [show 1 + (z.im:ℂ) * Complex.I = z by apply Complex.ext <;> simp [hz]] at he
  dsimp only at he
  have ht {δ : Type} (P : Matrix δ δ ℂ) :
      P ⊗ₖ (pulseNormalize D C z * pulseState D * (pulseNormalize D C z)ᴴ) =
      (trace (exp D))⁻¹ • (P ⊗ₖ (C*Cᴴ)) := by
    rw [he]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [mul_left_comm]
  rw [ht,ht]
  exact (pulse_gauge_scale K hd A B C hk).1

end QuantumCommon
