import QuantumCommon.Core
import QuantumUnified.Basic

/-! The two channel structures store the same finite list of Kraus operators.
The translations preserve that list, including its individual rank bounds. -/
namespace QuantumCommon

variable {a b h : ℕ} {τ : Type}

def fromUnifiedCPTP (Φ : QuantumUnified.CPTPMap a b) :
    BlockDiagMemory.CPTPMap (Fin a) (Fin b) :=
  ⟨⟨Φ.r, Φ.K⟩, Φ.trace_preserving⟩

def toUnifiedCPTP (Φ : BlockDiagMemory.CPTPMap (Fin a) (Fin b)) :
    QuantumUnified.CPTPMap a b :=
  ⟨Φ.krausLen, Φ.kraus, Φ.trace_preserving⟩

theorem fromUnifiedCPTP_apply (Φ : QuantumUnified.CPTPMap a b)
    (A : Matrix (Fin a) (Fin a) ℂ) :
    (fromUnifiedCPTP Φ).apply A = Φ.apply A := rfl

theorem toUnifiedCPTP_apply (Φ : BlockDiagMemory.CPTPMap (Fin a) (Fin b))
    (A : Matrix (Fin a) (Fin a) ℂ) :
    (toUnifiedCPTP Φ).apply A = Φ.apply A := rfl

def unifiedCPTPEquiv (a b : ℕ) :
    QuantumUnified.CPTPMap a b ≃ BlockDiagMemory.CPTPMap (Fin a) (Fin b) where
  toFun := fromUnifiedCPTP
  invFun := toUnifiedCPTP
  left_inv _ := rfl
  right_inv _ := rfl

theorem unified_rows_iff (X : τ → Matrix (Fin a) (Fin a) ℂ)
    (Y : τ → Matrix (Fin b) (Fin b) ℂ) :
    (∃ Φ : QuantumUnified.CPTPMap a b, ∀ i, Φ.apply (X i) = Y i) ↔ Exact X Y := by
  constructor
  · rintro ⟨Φ, hs⟩
    exact ⟨fromUnifiedCPTP Φ, hs⟩
  · rintro ⟨Φ, hs⟩
    exact ⟨toUnifiedCPTP Φ, hs⟩

theorem unified_rank_iff (k : ℕ) (X : τ → Matrix (Fin a) (Fin a) ℂ)
    (Y : τ → Matrix (Fin b) (Fin b) ℂ) :
    (∃ Φ : QuantumUnified.CPTPMap a b, (∀ t, (Φ.K t).rank ≤ k) ∧
      ∀ i, Φ.apply (X i) = Y i) ↔ RankExact k X Y := by
  constructor
  · rintro ⟨Φ, hk, hs⟩
    exact ⟨fromUnifiedCPTP Φ, hk, hs⟩
  · rintro ⟨Φ, hk, hs⟩
    exact ⟨toUnifiedCPTP Φ, hk, hs⟩

theorem unified_exact_iff (X : QuantumUnified.Experiment h a)
    (Y : QuantumUnified.Experiment h b) :
    QuantumUnified.ExactConvertible X Y ↔ Exact X Y :=
  unified_rows_iff X Y

end QuantumCommon
