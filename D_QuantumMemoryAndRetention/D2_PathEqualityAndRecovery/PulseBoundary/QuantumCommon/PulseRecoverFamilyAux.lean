import QuantumCommon.PulseRecoverFamilyOrder
import QuantumCommon.PulseRecoverFamilyExact

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Nonempty α] [Nonempty β]
variable (K : CPTPMap ι κ) (A : Matrix ι ι ℂ) (V : Matrix κ κ ℂ)
  {H : Matrix α α ℂ} {L : Matrix β β ℂ}
  {R P : Matrix ι ι ℂ} {S Q : Matrix κ κ ℂ}

theorem pulse_aux_interval (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : A * R * Aᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * S * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef) :
    K.apply (A * R * Aᴴ) ≤ (trace (exp H))⁻¹ • Q ∧
    (trace (exp H))⁻¹ • Q ≤ V * S * Vᴴ := by
  obtain ⟨hn,h⟩ := pulse_recover_weight hh hl ho
  rw [hp,hq,K.apply_smul]
  have ht := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hk)).smul hn
  have hq' := hs.smul (sub_nonneg.mpr h)
  exact ⟨by simpa only [smul_sub,sub_nonneg] using ht.nonneg,
    by simpa only [sub_smul,sub_nonneg] using hq'.nonneg⟩

theorem pulse_aux_order (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : A * R * Aᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * S * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef) :
    K.apply (A * R * Aᴴ) ≤ V * S * Vᴴ := by
  obtain ⟨h₁,h₂⟩ := pulse_aux_interval K A V hh hl ho hp hq hk hs
  exact h₁.trans h₂

theorem pulse_aux_eq (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : A * R * Aᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * S * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef)
    (hn : Q ≠ 0) (he : K.apply (A * R * Aᴴ) = V * S * Vᴴ) :
    pulseRate H = pulseRate L := by
  obtain ⟨h₁,h₂⟩ := pulse_aux_interval K A V hh hl ho hp hq hk hs
  rw [he] at h₁
  have he' := (le_antisymm h₂ h₁).trans hq
  have hh' := sub_eq_zero.mpr he'
  rw [← sub_smul,smul_eq_zero] at hh'
  have ht := inv_injective (sub_eq_zero.mp (hh'.resolve_right hn))
  unfold pulseRate
  rw [ht]

end QuantumCommon
