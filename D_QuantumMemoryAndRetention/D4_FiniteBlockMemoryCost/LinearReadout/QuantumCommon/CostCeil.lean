import QuantumCommon.DecisionZero
import QuantumCommon.RiskRepeat
import QuantumCommon.RiskForget

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

def extraCopies (d : ℕ) (η : ℝ) : ℕ :=
  ⌈(14*Real.log 2 + 2*Real.log (d:ℝ))/(-Real.log η)⌉₊

theorem copies_factor (hd : 0 < d) : 1 ≤ (2:ℝ)^14 * (d:ℝ)^2 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

theorem copies_scale (hd : 0 < d) {η : ℝ} (hp : 0 < η) (hs : η < 1) :
    η ^ extraCopies d η ≤ 1/((2:ℝ)^14 * (d:ℝ)^2) := by
  have h : (14*Real.log 2 + 2*Real.log (d:ℝ))/(-Real.log η) ≤ (extraCopies d η : ℝ) :=
    Nat.le_ceil _
  have he := (div_le_iff₀ (neg_pos.mpr (Real.log_neg hp hs))).mp h
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by norm_num) (by positivity), Real.log_one,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith

variable [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}

theorem copies_test (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hx : ∃ v, Q *ᵥ v = 0 ∧ P *ᵥ v ≠ 0) (hy : ∃ v, P *ᵥ v = 0 ∧ Q *ᵥ v ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ d : ℕ, 0 < d →
      let n := extraCopies d η
      ∃ E : Fin 3 → Matrix (Fin n → F) (Fin n → F) ℂ,
        (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1 ∧
        testRow E (tensorPowerMat P n) 1 = 0 ∧ testRow E (tensorPowerMat Q n) 0 = 0 ∧
        testRow E (tensorPowerMat P n) 2 ∈ Set.Icc 0 (1 / ((2:ℝ)^14 * (d:ℝ)^2)) ∧
        testRow E (tensorPowerMat Q n) 2 ∈ Set.Icc 0 (1 / ((2:ℝ)^14 * (d:ℝ)^2)) := by
  obtain ⟨T,ht,hs,h₁,h₀,η,hη,hη',hf,hg⟩ := decision_zero hp hq hx hy
  refine ⟨η,hη,hη',?_⟩
  intro d hd n
  obtain ⟨E,he,hs',h₁',h₀',hf',hg'⟩ := risk_repeat hp.1 hq.1 T ht hs h₁ h₀ n
  have hp' : 0 ≤ testRow T P 2 := risk_test_nonneg hp.1 ht 2
  have hq' : 0 ≤ testRow T Q 2 := risk_test_nonneg hq.1 ht 2
  refine ⟨E,he,hs',h₁',h₀',?_,?_⟩
  · rw [hf']
    exact ⟨pow_nonneg hp' _,(pow_le_pow_left₀ hp' hf n).trans (copies_scale hd hη hη')⟩
  · rw [hg']
    exact ⟨pow_nonneg hq' _,(pow_le_pow_left₀ hq' hg n).trans (copies_scale hd hη hη')⟩

end QuantumCommon
