import QuantumCommon.SteadyMarginal
import QuantumCommon.Fixed
import QuantumCommon.Join
import QuantumCommon.SpanConst
import CatalystCenterPetz.CatalystBootstrapLemmas

/-! Stationary auxiliary states of a finite channel. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker MatrixOrder ComplexOrder

variable {F E β : Type} [Fintype F] [Fintype E] [Fintype β]
  [DecidableEq F] [DecidableEq E] [DecidableEq β]

/-- Preparing a fixed system input does not change the auxiliary register. -/
theorem aux_prepare_channel (β : Type) [Fintype β] [DecidableEq β]
    {ρ : Matrix F F ℂ} (hρ : IsQuantumState ρ) :
    ∃ Ψ : CPTPMap β (F × β), ∀ X, Ψ.apply X = ρ ⊗ₖ X := by
  obtain ⟨Λ,hΛ⟩ := constant_state_channel Unit ρ hρ
  let e : β ≃ Unit × β := ⟨fun i => ((),i), Prod.snd, fun _ => rfl, fun _ => rfl⟩
  let B : Matrix Unit Unit ℂ := 1
  have hB : B.trace = 1 := by simp [B]
  refine ⟨relabel e (Equiv.refl _) (kronChannel Λ (CPTPMap.id β)), fun X => ?_⟩
  have ht : (B ⊗ₖ X).submatrix e e = X := by
    ext i j
    simp [B, e]
  have h := relabel_apply e (Equiv.refl _) (kronChannel Λ (CPTPMap.id β)) (B ⊗ₖ X)
  rw [ht, kron_apply, hΛ, hB, one_smul, CPTPMap.id_apply] at h
  exact h

/-- The first-register marginal is implemented by row selection. -/
theorem aux_marginal_channel (E β : Type) [Fintype E] [Fintype β]
    [DecidableEq E] [DecidableEq β] :
    ∃ Ψ : CPTPMap (E × β) β, ∀ X, Ψ.apply X = auxMarginal X := by
  let K : E → Matrix β (E × β) ℂ :=
    fun t => Matrix.of fun i p => if (t,i) = p then 1 else 0
  let e := Fintype.equivFin E
  have htp : ∑ r, (K (e.symm r))ᴴ * K (e.symm r) = 1 := by
    rw [← e.sum_comp]
    ext ⟨s,i⟩ ⟨t,j⟩
    simp [Matrix.sum_apply, Matrix.mul_apply, K, Matrix.one_apply, ite_and, apply_ite, eq_comm]
    split_ifs <;> simp_all
  refine ⟨{krausLen := Fintype.card E, kraus := fun r => K (e.symm r),
           trace_preserving := htp}, fun X => ?_⟩
  change ∑ r, K (e.symm r) * X * (K (e.symm r))ᴴ = _
  rw [← e.sum_comp]
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, K, auxMarginal]

theorem steady_state {b : ℕ} [NeZero b]
    (Φ : CPTPMap (F × Fin b) (E × Fin b)) {ρ : Matrix F F ℂ} (hρ : IsQuantumState ρ) :
    ∃ ω, IsQuantumState ω ∧ auxMarginal (Φ.apply (ρ ⊗ₖ ω)) = ω := by
  obtain ⟨Ψ,hΨ⟩ := aux_prepare_channel (Fin b) hρ
  obtain ⟨Λ,hΛ⟩ := aux_marginal_channel E (Fin b)
  let W := Λ.comp (Φ.comp Ψ)
  obtain ⟨ω,hω,he⟩ := CatalystCenterPetz.exists_cptp_fixed_density_matrix
    (NeZero.pos b) ⟨W.krausLen, W.kraus, W.trace_preserving⟩
  refine ⟨ω, ⟨(zero_psd_iff ω).mp hω.1,hω.2⟩, ?_⟩
  change W.apply ω = ω at he
  rwa [show W = Λ.comp (Φ.comp Ψ) from rfl, CPTPMap.comp_apply, CPTPMap.comp_apply, hΨ, hΛ] at he

end QuantumCommon
