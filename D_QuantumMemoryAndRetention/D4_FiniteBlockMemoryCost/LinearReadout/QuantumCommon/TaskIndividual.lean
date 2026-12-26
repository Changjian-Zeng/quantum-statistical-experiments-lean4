import QuantumCommon.RiskIndividual
import QuantumCommon.PolarBound

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}
    {T : Type} {Z : T → Type} [∀ t, Fintype (Z t)] {X Y : (t : T) → Z t → ℝ}

/-- Task-by-task feasibility, with no common intermediate measurement required. -/
def individualCopies (P Q : Matrix F F ℂ) (X Y : (t : T) → Z t → ℝ) (n : ℕ) : Prop :=
  ∀ t, ∃ M : Z t → Matrix (Fin n → F) (Fin n → F) ℂ,
    (∀ i, (M i).PosSemidef) ∧ (∑ i, M i = 1) ∧
    testRow M (tensorPowerMat P n) = X t ∧ testRow M (tensorPowerMat Q n) = Y t

theorem task_symmetric (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (n : ℕ) (h : individualCopies P Q X Y n) :
    cpCopies P Q ((Fintype.card F ^ 2 + n - 1).choose n) X Y n := by
  have he : (fun i => tensorPowerMat (![P,Q] i) n) =
      ![tensorPowerMat P n,tensorPowerMat Q n] := by
    funext i
    fin_cases i <;> rfl
  have h₀ : ∀ i, (![P,Q] i).IsHermitian := by
    intro i
    fin_cases i
    · exact hp.isHermitian
    · exact hq.isHermitian
  have hv := viaMemory_power_bound ![P,Q] h₀ n
  rw [he] at hv
  exact risk_individual hv h

omit [DecidableEq F] in
theorem task_source_nonempty (hp : IsQuantumState P) : Nonempty F := by
  by_contra he
  have : IsEmpty F := not_nonempty_iff.mp he
  have ht := hp.2
  simp [Matrix.trace] at ht

omit [DecidableEq F] in
theorem task_count_pos (hp : IsQuantumState P) (n : ℕ) :
    0 < (Fintype.card F ^ 2 + n - 1).choose n := by
  have : Nonempty F := task_source_nonempty hp
  have hc : 0 < Fintype.card F ^ 2 := pow_pos Fintype.card_pos _
  exact Nat.choose_pos (by omega)

end QuantumCommon
