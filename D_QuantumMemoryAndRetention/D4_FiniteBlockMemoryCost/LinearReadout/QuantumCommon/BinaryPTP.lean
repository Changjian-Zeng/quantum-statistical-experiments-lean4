import Counter
import QuantumCommon.PositiveOrder

/-! A single positive trace-preserving map acts simultaneously on the two rows. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

def binaryRows {I : Type} (A B : QCert.Sq I) : Fin 2 → QCert.Sq I := ![A,B]

variable {I J : Type}
theorem binary_joint_iff (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J)
    (A B : QCert.Sq I) (C D : QCert.Sq J) :
    (∀ i, T (binaryRows A B i) = binaryRows C D i) ↔ T A = C ∧ T B = D := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨ha,hb⟩ i
    fin_cases i
    · exact ha
    · exact hb

theorem binary_tensor_rows (A B : QCert.Sq I) (C D : QCert.Sq J) :
    binaryRows (A ⊗ₖ C) (B ⊗ₖ D) = fun i => binaryRows A B i ⊗ₖ binaryRows C D i := by
  funext i
  fin_cases i <;> rfl

variable [Fintype I] [Fintype J]

theorem state_iff_faithful (A : QCert.Sq I) : QCert.State A ↔ IsFaithfulState A :=
  Iff.rfl

theorem binary_faithful_iff (A B : QCert.Sq I) :
    (∀ i, IsFaithfulState (binaryRows A B i)) ↔ QCert.State A ∧ QCert.State B := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨ha,hb⟩ i
    fin_cases i
    · exact ha
    · exact hb

def positiveOfCert (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J) (hT : QCert.PTP T) : PositiveTP I J :=
  ⟨T,hT.1,hT.2⟩

theorem positive_cert (Φ : PositiveTP I J) : QCert.PTP Φ.act :=
  ⟨Φ.positive,Φ.trace_eq⟩

theorem cert_ptp_rows_iff {τ : Type} (X : τ → QCert.Sq I) (Y : τ → QCert.Sq J) :
    (∃ T : QCert.Sq I →ₗ[ℂ] QCert.Sq J, QCert.PTP T ∧ ∀ i, T (X i) = Y i) ↔
    PositiveExact X Y := by
  constructor
  · rintro ⟨T,ht,h⟩
    exact ⟨positiveOfCert T ht,h⟩
  · rintro ⟨Φ,h⟩
    exact ⟨Φ.act,positive_cert Φ,h⟩

theorem converts_iff_positive (A B : QCert.Sq I) (C D : QCert.Sq J) :
    QCert.Converts A B C D ↔ PositiveExact (binaryRows A B) (binaryRows C D) := by
  rw [← cert_ptp_rows_iff]
  simp only [QCert.Converts,binary_joint_iff]

theorem both_iff_positive (A B : QCert.Sq I) (C D : QCert.Sq J) :
    QCert.Both A B C D ↔
      PositiveExact (binaryRows A B) (binaryRows C D) ∧
      PositiveExact (binaryRows C D) (binaryRows A B) :=
  and_congr (converts_iff_positive A B C D) (converts_iff_positive C D A B)

end QuantumCommon
