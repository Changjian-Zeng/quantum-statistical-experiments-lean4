import QuantumCommon.WinPairStart

/-! Equal miss probabilities can give different direct preparation lengths. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

theorem winAux_ppt {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}
    (hx : ∀ i, IsQuantumState (X i)) (j m : ℕ) :
    binPPT (tensorPowerMat (X 0) j) (tensorPowerMat (X 1) j)
      (tensorPowerMat (winAux 0) m) (tensorPowerMat (winAux 1) m) ↔
      binFailure X ^ j ≤ (32/289)^m :=
  (binCo_power j m (hx 0) (hx 1) (winAux_states 0) binTwoE_unit).trans
    (winAux_power_rank _ _)

def winSeed (t : ℝ) : Fin 2 → Sq (Fin 2) := ![binFlagQubit t,binFlagPlus]

theorem winSeed_states {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ∀ i, IsQuantumState (winSeed t i) := by
  intro i
  fin_cases i
  · exact binFlagQubit_valid ht hu
  · exact binFlagPlus_state

theorem winSeed_failure (t : ℝ) : binFailure (winSeed t) = 1/2 :=
  binFlagQubit_miss t

theorem winSeed_target : winAux = winSeed (1/17) := by
  funext i
  fin_cases i
  · exact winAux_zero
  · exact winAux_one

theorem winSeed_four (j : ℕ) : (1/2:ℝ)^j ≤ 32/289 ↔ 4 ≤ j := by
  constructor
  · intro h
    by_contra! hn
    have h₃ : (1/2:ℝ)^3 ≤ 32/289 :=
      ((binFlag_half_order 3 j).mpr (by omega)).trans h
    norm_num at h₃
  · intro h
    exact ((binFlag_half_order j 4).mpr h).trans (by norm_num)

theorem winSeed_classical {t : ℝ} (ht : 0 < t) (hu : t < 1) (j : ℕ) :
    (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i => tensorPowerMat (winSeed t i) j) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) winAux) ↔ 4 ≤ j := by
  rw [winAux_classical (winSeed_states ht hu), winSeed_failure, winSeed_four]

theorem winSeed_direct (j : ℕ) :
    Exact (fun i => tensorPowerMat (winSeed (1/34) i) j) winAux ↔ 1 ≤ j := by
  rw [winSeed_target, show (1/34:ℝ) = 1/17/2 by norm_num]
  exact binFlagQubit_ordinary _ (by norm_num) (by norm_num) j

theorem winSeed_direct_power (j m : ℕ) :
    plainBlocks (winSeed (1/34)) winAux j m ↔ m ≤ j := by
  rw [winSeed_target, show (1/34:ℝ) = 1/17/2 by norm_num]
  exact binFlagQubit_direct_power _ (by norm_num) (by norm_num) j m

private theorem winSeed_half_bound (j : ℕ) :
    (tensorPowerMat (winSeed (1/2) 0) j -
      (((1/2:ℝ)^j:ℝ):ℂ) • tensorPowerMat (winSeed (1/2) 1) j).PosSemidef := by
  have h (a : ℝ) :
      (binFlagQubit (1/2) - (a:ℂ) • binFlagPlus).PosSemidef ↔ a ≤ 1/2 := by
    rw [binFlagQubit_rank (by norm_num) (by norm_num)]
    norm_num
  exact (binFlag_power_threshold (binFlagQubit_state (t := 1/2) (by norm_num)
    (by norm_num)).1 (binAnchor_unit 1) h j _).mpr le_rfl

theorem winSeed_half (j : ℕ) :
    Exact (fun i => tensorPowerMat (winSeed (1/2) i) j) winAux ↔ 4 ≤ j := by
  constructor
  · rintro ⟨T,hT⟩
    have hp := T.apply_posSemidef (winSeed_half_bound j)
    rw [CPTPMap.apply_sub, CPTPMap.apply_smul, hT 0, hT 1] at hp
    exact (winSeed_four j).mp ((winAux_rank _).mp hp)
  · intro h
    obtain ⟨_,_,h₁,h₂⟩ := (winSeed_classical (t := 1/2) (by norm_num) (by norm_num) j).mpr h
    exact exact_trans h₁ h₂

theorem winSeed_half_power (j m : ℕ) :
    plainBlocks (winSeed (1/2)) winAux j m ↔ (1/2:ℝ)^j ≤ (32/289)^m := by
  constructor
  · rintro ⟨T,hT⟩
    have hp := T.apply_posSemidef (winSeed_half_bound j)
    rw [CPTPMap.apply_sub, CPTPMap.apply_smul, hT 0, hT 1] at hp
    exact (winAux_power_rank m _).mp hp
  · intro h
    have hc := winAux_classical_power (winSeed_states (t := 1/2) (by norm_num) (by norm_num)) j m
    rw [winSeed_failure] at hc
    obtain ⟨_,_,h₁,h₂⟩ := hc.mpr h
    exact exact_trans h₁ h₂

end QuantumCommon
