import QuantumCommon.FcFaceMove

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {w L t ε s c d : ℝ}

theorem fcFace_scaled (u : WinFace X) (v : WinFace Y)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) (hc : 0 < c) (hd : 0 < d) (s : ℝ) :
    altCurve u d s - winDual C (altCurve v (d*c⁻¹) s) = d^s • altPath u v c s C := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  have e (A : Sq v.W) (a b : ℝ) :
      meanDualApply Ψ (a • (1 : Sq v.W) + b • A) =
        a • (1 : Sq u.W) + b • meanDualApply Ψ A := by
    simp only [meanDualApply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Finset.sum_add_distrib,← Finset.smul_sum,Ψ.trace_preserving]
  have hl := fcFace_curve_scale u (inv_pos.mpr hd) one_pos s
  have hr := fcFace_curve_scale v (inv_pos.mpr hd) (inv_pos.mpr hc) s
  rw [one_div,inv_inv,Real.inv_rpow hd.le,Real.rpow_neg hd.le,inv_inv] at hl
  rw [div_inv_eq_mul,mul_comm c⁻¹,inv_inv,Real.inv_rpow hd.le,Real.rpow_neg hd.le,inv_inv] at hr
  rw [altPath,hl,hr,winDual_eq,winDual_eq,e,add_sub_add_left_eq_sub,smul_sub]

theorem fcFace_scaled_move (u : WinFace X) (v : WinFace Y)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) {a b r : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ i, winSlope (a * (u.weakPos.1.eigenvalues i)⁻¹) r ≤
      winSlope (b * (u.weakPos.1.eigenvalues i)⁻¹) s)
    (hr : ∀ j, winSlope (b*d⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹) s ≤
      winSlope (a*c⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹) r)
    (h : (altPath u v c r C).PosSemidef) : (altPath u v d s C).PosSemidef := by
  have h₁ := altCurve_order (e := b) (d := a) (a := 0) (s := s) (t := r) u
    (by simpa only [zero_add] using hl)
  have h₂ := altDual_order u v hC
    (altCurve_order (e := a*c⁻¹) (d := b*d⁻¹) (a := 0) (s := r) (t := s) v
      (by simpa only [zero_add] using hr))
  have h₃ := h.smul (Real.rpow_pos_of_pos ha r).le
  rw [← fcFace_scaled u v hC hc ha] at h₃
  simp only [zero_smul,zero_add] at h₁ h₂
  have hh := (h₁.add h₃).add h₂
  rw [sub_add_sub_cancel,sub_add_sub_cancel,fcFace_scaled u v hC hd hb] at hh
  have hp := Real.rpow_pos_of_pos hb s
  simpa only [inv_smul_smul₀ hp.ne'] using hh.smul (inv_nonneg.mpr hp.le)

/-- A short central interval needs only one sample of each sign. The
    logarithmic bounds apply to the actual signed scale c. -/
theorem fcFace_near_step (u : WinFace X) (v : WinFace Y)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) {a r : ℝ}
    (hc : 0 < c) (hr : 1 < r) (hf : WinFits u v c L)
    (hs : 0 ≤ s ∧ 0 ≤ a ∨ s ≤ 0 ∧ a ≤ 0)
    (h₁ : (2*L+log r)*|s-a| ≤ 1)
    (h₂ : (2*L+log r)^2 * exp 1 * |s-a| ≤ log r)
    (h : (altPath u v c a C).PosSemidef) : (altPath u v (c*r*r) s C).PosSemidef := by
  have hr' := zero_lt_one.trans hr
  have hlog := log_pos hr
  obtain ⟨b,hb,hm⟩ := winPoly_move hr hs h₁ h₂
  refine fcFace_scaled_move u v hC hc (by positivity) hb (mul_pos hb hr') ?_ ?_ h
  · intro i
    exact (hm _ (inv_pos.mpr (u.weakPos.eigenvalues_pos i))
      (by linarith [(abs_le.mp (hf.1 i)).1]) (abs_le.mp (hf.1 i)).2).1
  · intro j
    have hpos := mul_pos (inv_pos.mpr hc) (inv_pos.mpr (v.weakPos.eigenvalues_pos j))
    have hz := log_div hpos.ne' hr'.ne'
    obtain ⟨hl,hu⟩ := abs_le.mp (hf.2 j)
    have hm' := (hm _ (div_pos hpos hr') (by linarith) (by linarith)).2
    rw [show b*r*(c*r*r)⁻¹*(v.weakPos.1.eigenvalues j)⁻¹ =
          b*(c⁻¹*(v.weakPos.1.eigenvalues j)⁻¹/r) by field_simp,
        show b*c⁻¹*(v.weakPos.1.eigenvalues j)⁻¹ =
          b*r*(c⁻¹*(v.weakPos.1.eigenvalues j)⁻¹/r) by field_simp]
    exact hm'

end QuantumCommon
