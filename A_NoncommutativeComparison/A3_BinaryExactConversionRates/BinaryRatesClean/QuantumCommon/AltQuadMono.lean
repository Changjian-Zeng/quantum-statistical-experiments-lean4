import QuantumCommon.AltQuadTrace
import QuantumCommon.AltCheck

/-! Monotonicity of each fixed certificate with respect to the scale. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {c p : ℝ} {T : Finset ℚ} {m : ℕ}

theorem altQuadMono_scalar (hc : 0 < c) (hcp : c ≤ p) (s : ℝ) :
    p^(-s) / s ≤ c^(-s) / s := by
  have h := winRawMoments_scalar hc hcp s
  rw [mul_sub] at h
  simpa only [div_eq_mul_inv,mul_comm] using sub_nonneg.mp h

variable (u : WinFace X) (v : WinFace Y)

omit [DecidableEq I] in
theorem altQuadMono_weight (hy : (Y 0).PosSemidef) (hc : 0 < c) (hcp : c ≤ p) (q : ℚ)
    (x : u.W → ℂ) :
    (altQuadTraceWeight u v c q x - altQuadTraceWeight u v p q x).PosSemidef := by
  have h : (altQuadTracePower v q).PosSemidef := by
    rw [altQuadTracePower, ← winFace_read v hy, winPower_eq]
    exact (mpow_posDef v.weakPos _).posSemidef.conjTranspose_mul_mul_same v.J
  rw [altQuadTraceWeight,altQuadTraceWeight,← sub_smul]
  exact ((posSemidef_vecMulVec_self_star x).transpose.kronecker h).smul
    (sub_nonneg.mpr (altQuadMono_scalar hc hcp _))

/-- The matrix need not preserve trace or map one prescribed row to another. -/
theorem altQuad_mono (hy : (Y 0).PosSemidef) (hc : 0 < c) (hcp : c ≤ p) (q : ℚ)
    (x : u.W → ℂ) {C : Sq (u.W × v.W)} (hC : C.PosSemidef) :
    altQuad u v c q x C ≤ altQuad u v p q x C := by
  have h := altTrace_nonneg (altQuadMono_weight u v hy hc hcp q x) hC
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  rw [altQuadTrace_eq,altQuadTrace_eq]
  exact sub_le_sub_left (sub_nonneg.mp h) _

theorem altSum_mono (hy : (Y 0).PosSemidef) (hc : 0 < c) (hcp : c ≤ p)
    (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ)
    {C : Sq (u.W × v.W)} (hC : C.PosSemidef) :
    altSum u v c q z C ≤ altSum u v p q z C :=
  Finset.sum_le_sum fun i _ => altQuad_mono u v hy hc hcp (q i).val (altRatVec (z i)) hC

/-- The same signed equality coefficients cancel on the entire trace slice. -/
theorem altCheck_antitone (hy : (Y 0).PosSemidef) (hc : 0 < c) (hcp : c ≤ p)
    (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ) (w : AltRow u.W v.W → ℚ) :
    (altCheck u v c q z w - altCheck u v p q z w).PosSemidef := by
  have hd : 0 < (Fintype.card u.W : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold altCheck
  apply altSlice_psd ((altSlack_hermitian _ _ _).sub (altSlack_hermitian _ _ _)) hd
  intro C hC
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re,
    altSlack_trace _ (altAugment_line u v _ (altSum_line u v c q z) w) hd 0 hC,
    altSlack_trace _ (altAugment_line u v _ (altSum_line u v p q z) w) hd 0 hC]
  exact sub_nonneg.mpr (sub_le_sub_left (add_le_add_left
    (altSum_mono u v hy hc hcp q z hC.1) _) _)

theorem altCheck_mono (hy : (Y 0).PosSemidef) (hc : 0 < c) (hcp : c ≤ p)
    (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ) (w : AltRow u.W v.W → ℚ)
    (hp : (altCheck u v p q z w).PosDef) : (altCheck u v c q z w).PosDef := by
  simpa only [sub_add_cancel] using
    PosDef.posSemidef_add (altCheck_antitone u v hy hc hcp q z w) hp

theorem altFails_antitone (hy : (Y 0).PosSemidef) (hc : 0 < c) (hcp : c ≤ p)
    (h : AltFails u v p T) : AltFails u v c T := by
  obtain ⟨n,hn,q,z,w,hp⟩ := h
  exact ⟨n,hn,q,z,w,altCheck_mono u v hy hc hcp q z w hp⟩

end QuantumCommon
