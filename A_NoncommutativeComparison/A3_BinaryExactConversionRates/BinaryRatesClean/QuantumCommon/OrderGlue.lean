import QuantumCommon.OrderShort
import QuantumCommon.ScaleBlock
import QuantumCommon.PositiveOrder

/-! Saturated endpoint comparison: a common input component determines
the complete output on the shorted auxiliary state. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem order_tilt_of_scaled (hx : 0 < x) (hy : 0 < y)
    (h : (B - (y:ℂ) • P).PosSemidef) :
    ∃ t, (tiltRow B t - (x:ℂ) • P).PosSemidef := by
  have hxy := div_pos hx hy
  refine ⟨log (x/y), ?_⟩
  have h' := h.smul (show (0:ℂ) ≤ ((x/y:ℝ):ℂ) by exact_mod_cast hxy.le)
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ x hy.ne'] at h'
  rwa [tiltRow, Real.exp_log hxy]

omit [DecidableEq I] in
theorem order_normalize (hp : P.PosSemidef) (hx : 0 < x)
    (e : P.trace.re = x) : ∃ W : Sq I, IsQuantumState W ∧ (x:ℂ) • W = P := by
  have ht : P.trace = (x:ℂ) := Complex.ext e (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ⟨(x:ℂ)⁻¹ • P, ⟨hp.smul (by exact_mod_cast (inv_pos.mpr hx).le), ?_⟩, ?_⟩
  · rw [trace_smul, ht, smul_eq_mul, inv_mul_cancel₀ hn]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

omit [DecidableEq I] [DecidableEq J] in
theorem order_map_mono (T : PositiveTP J I) (hx : 0 < x)
    (h : (A - (x:ℂ) • T.act K).PosSemidef) (hk : (K-S).PosSemidef) :
    (A - (x:ℂ) • T.act S).PosSemidef := by
  have h' := h.add ((T.positive _ hk).smul (show (0:ℂ) ≤ (x:ℂ) by exact_mod_cast hx.le))
  rwa [map_sub, smul_sub, sub_add_sub_cancel] at h'

theorem short_output (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef)
    (hp : P.PosSemidef) (hpA : (A-P).PosSemidef)
    (hpB : ∃ t, (tiltRow B t-P).PosSemidef) (ep : P.trace.re = commonProfile A B 0)
    (hs : S.PosSemidef) (hsK : (K-S).PosSemidef)
    (hsL : ∃ t, (tiltRow L t-S).PosSemidef) (es : S.trace.re = commonProfile K L 0)
    (hx : 0 < x) (hy : 0 < y) (he : x = commonProfile A B 0)
    {Z : Sq (I × J)} (hz : Z.PosSemidef) (ez : Z.trace = S.trace)
    (hA : (A ⊗ₖ K - (x:ℂ) • Z).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • Z).PosSemidef) : (x:ℂ) • Z = P ⊗ₖ S := by
  obtain ⟨h₁,h₂,h₃⟩ := short_tensor ha hb hk hl hp hpA hpB ep hs hsK hsL es
  refine short_unique (ha.kronecker hk) (hb.kronecker hl)
    (hz.smul (show (0:ℂ) ≤ (x:ℂ) by exact_mod_cast hx.le)) hA
    (order_tilt_of_scaled hx hy hB) ?_ (hp.kronecker hs) h₁ h₂ h₃
  rw [← h₃, trace_kronecker, trace_smul, smul_eq_mul, ez]
  have et : P.trace = (x:ℂ) := Complex.ext (ep.trans he.symm)
    (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  rw [et]

end QuantumCommon
