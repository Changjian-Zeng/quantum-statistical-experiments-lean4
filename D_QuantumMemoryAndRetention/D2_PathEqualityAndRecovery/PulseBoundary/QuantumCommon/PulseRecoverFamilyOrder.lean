import QuantumCommon.PulseRecoverFamilyEdge
import QuantumCommon.PulseRecoverState

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]
variable (K : CPTPMap ι κ) (A : Matrix ι ι ℂ) (V : Matrix κ κ ℂ)
  {H P : Matrix ι ι ℂ} {L Q : Matrix κ κ ℂ}

theorem pulse_recover_weight (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L) :
    0 ≤ (trace (exp H))⁻¹ ∧ (trace (exp H))⁻¹ ≤ (trace (exp L))⁻¹ := by
  have hx := pulse_exp_positive hh
  have hy := pulse_exp_positive hl
  have h := carry_trace_positive hx
  have k := carry_trace_positive hy
  have hle : (trace (exp L)).re ≤ (trace (exp H)).re :=
    (Real.log_le_log_iff k h).mp (neg_le_neg_iff.mp ho)
  have hx' : trace (exp H) = ((trace (exp H)).re : ℂ) :=
    Complex.ext rfl (posSemidef_trace_im_zero hx.posSemidef)
  have hy' : trace (exp L) = ((trace (exp L)).re : ℂ) :=
    Complex.ext rfl (posSemidef_trace_im_zero hy.posSemidef)
  rw [hx',hy',← Complex.ofReal_inv,← Complex.ofReal_inv]
  exact ⟨Complex.nonneg_iff.mpr ⟨(inv_pos.mpr h).le,rfl⟩,
    Complex.le_def.mpr ⟨by simpa only [one_div,Complex.ofReal_re] using (one_div_le_one_div_of_le k hle),rfl⟩⟩

theorem pulse_recover_interval (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : A * pulseState H * Aᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * pulseState L * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef) :
    K.apply (A * pulseState H * Aᴴ) ≤ (trace (exp H))⁻¹ • Q ∧
    (trace (exp H))⁻¹ • Q ≤ V * pulseState L * Vᴴ := by
  obtain ⟨hn,h⟩ := pulse_recover_weight hh hl ho
  rw [hp,hq,K.apply_smul]
  have ht := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hk)).smul hn
  have hq' := hs.smul (sub_nonneg.mpr h)
  exact ⟨by simpa only [smul_sub,sub_nonneg] using ht.nonneg,
    by simpa only [sub_smul,sub_nonneg] using hq'.nonneg⟩

theorem pulse_family_order (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : A * pulseState H * Aᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * pulseState L * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef) :
    K.apply (A * pulseState H * Aᴴ) ≤ V * pulseState L * Vᴴ := by
  obtain ⟨h₁,h₂⟩ := pulse_recover_interval K A V hh hl ho hp hq hk hs
  exact h₁.trans h₂

theorem pulse_family_eq (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : A * pulseState H * Aᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * pulseState L * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef)
    (hn : Q ≠ 0) (he : K.apply (A * pulseState H * Aᴴ) = V * pulseState L * Vᴴ) :
    pulseRate H = pulseRate L := by
  obtain ⟨h₁,h₂⟩ := pulse_recover_interval K A V hh hl ho hp hq hk hs
  rw [he] at h₁
  have he' := (le_antisymm h₂ h₁).trans hq
  have hh' := sub_eq_zero.mpr he'
  rw [← sub_smul,smul_eq_zero] at hh'
  have ht := inv_injective (sub_eq_zero.mp (hh'.resolve_right hn))
  unfold pulseRate
  rw [ht]

end QuantumCommon
