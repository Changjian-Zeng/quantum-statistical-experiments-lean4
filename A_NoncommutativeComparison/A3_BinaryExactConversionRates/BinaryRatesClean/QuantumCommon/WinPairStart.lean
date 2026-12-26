import QuantumCommon.WinPair

/-! Sharp thresholds for preparation through a finite diagonal intermediate. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder

set_option maxHeartbeats 1000000

theorem winAux_zero : winAux 0 = binFlagQubit (1/17) := by
  change realDiag winD = realDiag ![1-1/17,1/17]
  norm_num [winD]

theorem winAux_one : winAux 1 = binFlagPlus := by
  change vecProj binTwoE = binFlagPlus
  ext i j : 1
  have h : vecProj binTwoE i j = ((1/2:ℝ):ℂ) :=
    (mul_comm _ _).trans (binTwoE_weight i)
  rw [h, binFlagPlus_entries]
  norm_num

theorem winAux_rank (a : ℝ) :
    (winAux 0 - (a:ℂ) • winAux 1).PosSemidef ↔ a ≤ 32/289 := by
  rw [winAux_zero, winAux_one, binFlagQubit_rank (by norm_num) (by norm_num)]
  norm_num

theorem winAux_power_rank (m : ℕ) (a : ℝ) :
    (tensorPowerMat (winAux 0) m - (a:ℂ) • tensorPowerMat (winAux 1) m).PosSemidef ↔
      a ≤ (32/289)^m :=
  binFlag_power_threshold (realDiag_pos winD_pos) binTwoE_unit winAux_rank m a

variable {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}

theorem winAux_classical (hx : ∀ i, IsQuantumState (X i)) (j : ℕ) :
    (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i => tensorPowerMat (X i) j) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) winAux) ↔
    binFailure X ^ j ≤ 32/289 := by
  have h := binStart_general j (hx 0) (hx 1) (winAux_states 0) binTwoE_unit
  rw [show ![X 0,X 1] = X by funext i; fin_cases i <;> rfl] at h
  exact h.trans (winAux_rank _)

theorem winAux_classical_power (hx : ∀ i, IsQuantumState (X i)) (j m : ℕ) :
    (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i => tensorPowerMat (X i) j) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) (fun i => tensorPowerMat (winAux i) m)) ↔
    binFailure X ^ j ≤ (32/289)^m := by
  have h := binStart_general_power j m (hx 0) (hx 1) (winAux_states 0) binTwoE_unit
  rw [show ![X 0,X 1] = X by funext i; fin_cases i <;> rfl] at h
  exact h.trans (winAux_power_rank m _)

theorem winAux_count (hx : ∀ i, IsQuantumState (X i)) (hu : binFailure X < 1) (j : ℕ) :
    (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i => tensorPowerMat (X i) j) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) winAux) ↔
    binFlagCount (289/32) (binFailure X) ≤ j := by
  have hq : 0 ≤ binFailure X := (binMiss_data (Z := X 1) (hx 0)).2.2.2.1
  rw [winAux_classical hx, ← binFlag_count _ (by norm_num) hq hu]
  norm_num

theorem winAux_start (hx : ∀ i, IsQuantumState (X i)) (hu : binFailure X < 1) :
    Exact (fun i => tensorPowerMat (X i) (binFlagCount (289/32) (binFailure X))) winAux := by
  obtain ⟨_,_,h₁,h₂⟩ := (winAux_count hx hu _).mpr le_rfl
  exact exact_trans h₁ h₂

end QuantumCommon
