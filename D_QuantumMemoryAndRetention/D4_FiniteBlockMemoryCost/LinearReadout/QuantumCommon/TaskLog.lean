import QuantumCommon.TaskIndividual
import QuantumCommon.RiskDimension
import QuantumCommon.TaskSpan

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}
    {T : Type} {Z : T → Type} [∀ t, Fintype (Z t)] {X Y : (t : T) → Z t → ℝ}

theorem task_lift (hp : IsQuantumState P) {η : ℝ} (hc : copyComparison P Q η)
    (hd : 0 < d) {n : ℕ} (h : cpCopies P Q d X Y n) :
    cpCopies P Q 2 X Y (n + extraCopies d η) := by
  rw [cp_copies_eq] at h ⊢
  have : ∀ t, Nonempty (Z t) := task_nonempty (tensorPowerMat_isQuantumState hp n) hd h
  exact hc d hd T Z X Y n h

theorem task_log_size (F : Type) [Fintype F] (n : ℕ) (η : ℝ) :
    extraCopies ((n+1)^(Fintype.card F ^ 2)) η =
      ⌈(14*Real.log 2 + 2*(Fintype.card F : ℝ)^2 * Real.log ((n:ℝ)+1))/(-Real.log η)⌉₊ := by
  unfold extraCopies
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow,Nat.cast_pow,← mul_assoc]

/-- The additional copy counts are explicit. No task count or output size occurs in them. -/
theorem task_log (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ n : ℕ,
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      individualCopies P Q X Y n →
      cpCopies P Q 2 X Y (n + extraCopies ((Fintype.card F ^ 2 + n - 1).choose n) η) ∧
      cpCopies P Q 2 X Y (n +
        ⌈(14*Real.log 2 + 2*(Fintype.card F : ℝ)^2 * Real.log ((n:ℝ)+1))/(-Real.log η)⌉₊) := by
  obtain ⟨hx,hy⟩ := (decision_incomparable hp hq).mp ⟨hPQ,hQP⟩
  obtain ⟨η,hη,hη',hc⟩ := task_power hp hq hx hy
  refine ⟨η,hη,hη',?_⟩
  intro n T Z inst X Y h
  have h₁ := task_symmetric hp.1 hq.1 n h
  have hd := task_count_pos hp n
  refine ⟨task_lift hp hc hd h₁,?_⟩
  rw [← task_log_size F n η]
  exact task_lift hp hc (by positivity) (cp_copies_mono hd (task_span F n) h₁)

end QuantumCommon
