import QuantumCommon.Core
import QuantumCommon.UnifiedPos

/-! The admissible linear maps are specified on the entire matrix algebra.
The same map must satisfy all the rows. No amplification is required here. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι ο κ τ : Type} [Fintype ι] [Fintype ο] [Fintype κ]

structure PositiveTP (ι ο : Type) [Fintype ι] [Fintype ο] where
  act : Matrix ι ι ℂ →ₗ[ℂ] Matrix ο ο ℂ
  positive : ∀ A, A.PosSemidef → (act A).PosSemidef
  trace_eq : ∀ A, (act A).trace = A.trace

def PositiveExact (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  ∃ Φ : PositiveTP ι ο, ∀ i, Φ.act (X i) = Y i

theorem positive_exact_refl (X : τ → Matrix ι ι ℂ) : PositiveExact X X :=
  ⟨⟨LinearMap.id, fun _ h => h, fun _ => rfl⟩, fun _ => rfl⟩

theorem positive_exact_trans {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {Z : τ → Matrix κ κ ℂ} (a : PositiveExact X Y) (b : PositiveExact Y Z) :
    PositiveExact X Z := by
  obtain ⟨Φ, hΦ⟩ := a
  obtain ⟨Ψ, hΨ⟩ := b
  refine ⟨⟨Ψ.act.comp Φ.act, fun A h => Ψ.positive _ (Φ.positive A h),
    fun A => (Ψ.trace_eq _).trans (Φ.trace_eq A)⟩, fun i => ?_⟩
  exact (congrArg Ψ.act (hΦ i)).trans (hΨ i)

theorem positive_valid {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    (h : PositiveExact X Y) (hx : ∀ i, IsQuantumState (X i)) :
    ∀ i, IsQuantumState (Y i) := by
  obtain ⟨Φ, hΦ⟩ := h
  intro i
  rw [← hΦ i]
  exact ⟨Φ.positive _ (hx i).1, (Φ.trace_eq _).trans (hx i).2⟩

theorem exact_positive [DecidableEq ι] [DecidableEq ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    (h : Exact X Y) : PositiveExact X Y := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨⟨Φ.toLinearMap, fun _ h => Φ.apply_posSemidef h, Φ.apply_trace⟩, hΦ⟩

theorem unified_ptp_iff {h a b : ℕ} (X : QuantumUnified.Experiment h a)
    (Y : QuantumUnified.Experiment h b) :
    QuantumUnified.PTPConvertible X Y ↔ PositiveExact X Y := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.toLinearMap, fun A ha =>
      (unified_psd_iff _).mp (Φ.map_psd A ((unified_psd_iff A).mpr ha)), Φ.map_trace⟩, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.act, fun A ha =>
      (unified_psd_iff _).mpr (Φ.positive A ((unified_psd_iff A).mp ha)), Φ.trace_eq⟩, hΦ⟩

end QuantumCommon
