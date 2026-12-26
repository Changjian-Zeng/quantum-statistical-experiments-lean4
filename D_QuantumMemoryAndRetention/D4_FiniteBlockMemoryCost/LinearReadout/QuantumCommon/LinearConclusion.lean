import QuantumCommon.LinearCopies
import QuantumCommon.LinearSource
import QuantumCommon.TaskPlateau

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}

theorem linear_gap (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ d : ℕ, 2 ≤ d →
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      (∃ n, cpCopies P Q d X Y n) →
      ∃ a b : ℕ, IsLeast {n | cpCopies P Q d X Y n} a ∧
        IsLeast {n | cpCopies P Q 2 X Y n} b ∧
        a ≤ b ∧ b ≤ a + ⌈Real.log (12424*(d:ℝ))/(-Real.log η)⌉₊ :=
  cp_linear_gap linear_mixed hp hq hPQ hQP

theorem linear_plateau (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ k d : ℕ, 2 ≤ k → k ≤ d →
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      (∃ n, cpCopies P Q d X Y n) →
      recordGap (cpCopies P Q d X Y) (cpCopies P Q k X Y) (linearCopies d η) := by
  obtain ⟨η,hη,hη',h⟩ := linear_gap hp hq hPQ hQP
  refine ⟨η,hη,hη',?_⟩
  intro k d hk hd T Z inst X Y ha
  exact task_between hk hd (h d (hk.trans hd) T Z X Y ha)

theorem linear_individual (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ n : ℕ,
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      individualCopies P Q X Y n →
      cpCopies P Q 2 X Y (n + linearCopies ((Fintype.card F ^ 2 + n - 1).choose n) η) ∧
      cpCopies P Q 2 X Y (n +
        ⌈(Real.log 12424 + (Fintype.card F : ℝ)^2 * Real.log ((n:ℝ)+1))/(-Real.log η)⌉₊) :=
  linear_log linear_mixed hp hq hPQ hQP

end QuantumCommon
