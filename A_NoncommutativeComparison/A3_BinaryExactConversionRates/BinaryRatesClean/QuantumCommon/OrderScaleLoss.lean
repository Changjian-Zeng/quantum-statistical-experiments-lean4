import QuantumCommon.OrderDomain
import QuantumCommon.MaskGain
import QuantumCommon.Discard

/-! A single loss factor works for all output dimensions and all scales.
The second auxiliary operator need not have trace one. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J] {K V : Sq J}

omit [DecidableEq J] in
private theorem loss_normalize (hk : IsQuantumState K) (hv : V.PosSemidef)
    (hvn : V ≠ 0) (hvk : supportedIn V K) :
    ∃ (c : ℝ) (U : Sq J), 0 < c ∧ c ≤ 1 ∧ IsQuantumState U ∧
      (V.trace.re:ℂ) • U = V ∧ (K - (c:ℂ) • U).PosSemidef := by
  have hw := mask_trace_pos hv hvn
  obtain ⟨U,hu,eu⟩ := order_normalize hv hw rfl
  obtain ⟨s,hs⟩ := hvk
  let c := (exp s)⁻¹ * V.trace.re
  have hc := mul_pos (inv_pos.mpr (exp_pos s)) hw
  have hku : (K - (c:ℂ) • U).PosSemidef := by
    have h := hs.smul (show (0:ℂ) ≤ (((exp s)⁻¹:ℝ):ℂ) by
      exact_mod_cast (inv_pos.mpr (exp_pos s)).le)
    rw [smul_sub,tiltRow,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ (exp_pos s).ne',
      Complex.ofReal_one,one_smul,← eu,smul_smul,← Complex.ofReal_mul] at h
    exact h
  refine ⟨c,U,hc,?_,hu,eu,hku⟩
  have hh := (Complex.nonneg_iff.mp hku.trace_nonneg).1
  rwa [trace_sub,hk.2,trace_smul,hu.2,smul_eq_mul,mul_one,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re,sub_nonneg] at hh

theorem scale_loss_state (hk : IsQuantumState K) (hv : V.PosSemidef) (hvn : V ≠ 0)
    (hvk : supportedIn V K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Sq I) (x y : ℝ),
      0 < x → 0 < y → ∀ T : PositiveTP J (I × J),
      (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef →
      (B ⊗ₖ V - (y:ℂ) • T.act V).PosSemidef →
      ∃ W : Sq I, IsQuantumState W ∧ (A - ((c*x:ℝ):ℂ) • W).PosSemidef ∧
        (B - ((c*y:ℝ):ℂ) • W).PosSemidef := by
  obtain ⟨c,U,hc,hc',hu,eu,hku⟩ := loss_normalize hk hv hvn hvk
  refine ⟨c,hc,?_⟩
  intro I f d A B x y hx hy T hA hB
  obtain ⟨Φ,hΦ⟩ := exact_positive (exact_drop (binaryRows A B) (binaryRows K U) (by
    intro i
    fin_cases i
    · exact hk.2
    · exact hu.2))
  have eA : Φ.act (A ⊗ₖ K) = A := hΦ 0
  have eB : Φ.act (B ⊗ₖ U) = B := hΦ 1
  let W := Φ.act (T.act U)
  have hw : W.PosSemidef := Φ.positive _ (T.positive _ hu.1)
  refine ⟨W,⟨hw,by unfold W; rw [Φ.trace_eq,T.trace_eq,hu.2]⟩,?_,?_⟩
  · have h := Φ.positive _ (order_map_mono T hx hA hku)
    rw [map_sub,eA,map_smul,map_smul,map_smul,smul_smul,← Complex.ofReal_mul,mul_comm x c] at h
    exact h
  · have hV : (V.trace.re:ℂ) • (B ⊗ₖ U) = B ⊗ₖ V := by
      conv => rhs; rw [← eu]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    have h₀ : (B ⊗ₖ U - (y:ℂ) • T.act U).PosSemidef := by
      have hp := mask_trace_pos hv hvn
      have h := hB.smul (show (0:ℂ) ≤ ((V.trace.re:ℂ)⁻¹) by exact_mod_cast (inv_pos.mpr hp).le)
      have e : (V.trace.re:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [smul_sub,← hV,inv_smul_smul₀ e] at h
      have et : T.act V = (V.trace.re:ℂ) • T.act U := by rw [← map_smul,eu]
      rwa [et,smul_comm _ (y:ℂ),inv_smul_smul₀ e] at h
    have h₁ := Φ.positive _ h₀
    rw [map_sub,eB,map_smul] at h₁
    have h₂ := hw.smul (show (0:ℂ) ≤ (y:ℂ) - ((c*y:ℝ):ℂ) by
      exact_mod_cast sub_nonneg.mpr (mul_le_of_le_one_left hy.le hc'))
    rw [sub_smul] at h₂
    exact sub_add_sub_cancel B ((y:ℂ) • W) (((c*y:ℝ):ℂ) • W) ▸
      (show (B - (y:ℂ) • W + ((y:ℂ) • W - ((c*y:ℝ):ℂ) • W)).PosSemidef from h₁.add h₂)

theorem scale_loss (hk : IsQuantumState K) (hv : V.PosSemidef) (hvn : V ≠ 0)
    (hvk : supportedIn V K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Sq I) (x y t : ℝ),
      0 < x → 0 < y → exp t = x/y → ∀ T : PositiveTP J (I × J),
      (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef →
      (B ⊗ₖ V - (y:ℂ) • T.act V).PosSemidef →
      c*x ≤ sSup (commonTraces A (tiltRow B t)) := by
  obtain ⟨c,hc,h⟩ := scale_loss_state hk hv hvn hvk
  refine ⟨c,hc,?_⟩
  intro I f d A B x y t hx hy he T hA hB
  obtain ⟨W,hw,hW,hB'⟩ := h I A B x y hx hy T hA hB
  have hp := mul_pos hc hx
  refine le_csSup ⟨_,subtrace_le⟩ ⟨((c*x:ℝ):ℂ) • W,
    hw.1.smul (show (0:ℂ) ≤ ((c*x:ℝ):ℂ) by exact_mod_cast hp.le),hW,?_,?_⟩
  · have hh := hB'.smul (show (0:ℂ) ≤ (exp t:ℂ) by exact_mod_cast (exp_pos t).le)
    have e : exp t * (c*y) = c*x := by rw [he,mul_left_comm,div_mul_cancel₀ _ hy.ne']
    rwa [smul_sub,smul_smul,← Complex.ofReal_mul,e] at hh
  · rw [trace_smul,hw.2,smul_eq_mul,mul_one,Complex.ofReal_re]

end QuantumCommon
