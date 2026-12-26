import QuantumCommon.TaskMinimum
import QuantumCommon.TaskCP
import QuantumCommon.DecisionSupport

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}

def cpCopies (P Q : Matrix F F ℂ) (d : ℕ)
    {T : Type} {Z : T → Type} [∀ t, Fintype (Z t)]
    (X Y : (t : T) → Z t → ℝ) (n : ℕ) : Prop :=
  cpTaskRecord (tensorPowerMat P n) (tensorPowerMat Q n) d X Y

theorem cp_copies_eq (P Q : Matrix F F ℂ) (d : ℕ)
    {T : Type} {Z : T → Type} [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ) :
    cpCopies P Q d X Y = taskCopies P Q d X Y := by
  funext n
  exact propext cp_task_iff

/-- The constant depends only on the source. The number of classical labels is
finite but not fixed. Each requested experiment has a finite outcome type. -/
theorem cp_task_gap (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ d : ℕ, 2 ≤ d →
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      (∃ n, cpCopies P Q d X Y n) →
      ∃ a b : ℕ, IsLeast {n | cpCopies P Q d X Y n} a ∧
        IsLeast {n | cpCopies P Q 2 X Y n} b ∧
        a ≤ b ∧ b ≤ a + ⌈(14*Real.log 2 + 2*Real.log (d:ℝ))/(-Real.log η)⌉₊ := by
  obtain ⟨hx,hy⟩ := (decision_incomparable hp hq).mp ⟨hPQ,hQP⟩
  obtain ⟨η,hη,hη',h⟩ := task_gap hp hq hx hy
  refine ⟨η,hη,hη',?_⟩
  intro d hd T Z inst X Y
  rw [cp_copies_eq P Q d X Y,cp_copies_eq P Q 2 X Y]
  exact h d hd T Z X Y

end QuantumCommon
