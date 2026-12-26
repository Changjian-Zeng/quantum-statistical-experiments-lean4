import QuantumCommon.FcOneBlocks

/-! A positive square recurrence and its scalar restriction. -/
noncomputable section
namespace QuantumCommon
open QCert

def jdPositive {I : Type} [Fintype I] [DecidableEq I] (U : Sq I) : ℕ → Sq I
  | 0 => U
  | n + 1 => (jdPositive U n + jdPositive U n - 1)^2

def jdPeak (b : ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => (jdPeak b n + jdPeak b n - 1)^2

end QuantumCommon
