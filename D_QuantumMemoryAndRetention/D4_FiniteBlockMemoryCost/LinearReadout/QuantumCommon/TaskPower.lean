import QuantumCommon.TaskTransfer
import QuantumCommon.RiskPowerAdd

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {T : Type} [Fintype F] [DecidableEq F]
    {P Q : Matrix F F ℂ} {Z : T → Type} [∀ t, Fintype (Z t)]
    {X Y : (t : T) → Z t → ℝ}

theorem task_join {n m : ℕ} (h : taskRecord
    (tensorPowerMat P n ⊗ₖ tensorPowerMat P m) (tensorPowerMat Q n ⊗ₖ tensorPowerMat Q m) 2 X Y) :
    taskCopies P Q 2 X Y (n + m) := by
  obtain ⟨J,inst,A,ha,hm⟩ := h
  obtain ⟨B,hb,h⟩ := risk_power_join n m A ha
  refine ⟨J,inst,B,hb,?_⟩
  intro t
  obtain ⟨M,hM,hs,hx,hy⟩ := hm t
  refine ⟨M,hM,hs,?_,?_⟩
  · rw [← hx]
    funext i
    simp only [recordLaw,h]
  · rw [← hy]
    funext i
    simp only [recordLaw,h]

/-- The same source parameter works for all dimensions, encoders and families of tasks. -/
def copyComparison (P Q : Matrix F F ℂ) (η : ℝ) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] [∀ t, Nonempty (Z t)]
    (X Y : (t : T) → Z t → ℝ) (n : ℕ),
    taskCopies P Q d X Y n → taskCopies P Q 2 X Y (n + extraCopies d η)

theorem task_power (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hx : ∃ v, Q *ᵥ v = 0 ∧ P *ᵥ v ≠ 0) (hy : ∃ v, P *ᵥ v = 0 ∧ Q *ᵥ v ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ copyComparison P Q η := by
  obtain ⟨η,hη,hη',h⟩ := copies_test hp hq hx hy
  refine ⟨η,hη,hη',?_⟩
  intro d hd T Z inst nemp X Y n hn
  obtain ⟨E,he,hs,h₁,h₀,hf,hg⟩ := h d hd
  apply task_join
  exact task_transfer hd (tensorPowerMat_isQuantumState hp n) (tensorPowerMat_isQuantumState hq n)
    (tensorPowerMat_isQuantumState hp _) (tensorPowerMat_isQuantumState hq _) E he hs h₁ h₀ hf hg hn

end QuantumCommon
