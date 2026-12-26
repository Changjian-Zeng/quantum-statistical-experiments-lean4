import ArcResult

noncomputable section
namespace ArcRates
open ArcForms SlopeForms JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

def phaseRates : Set ℝ := {r : ℝ | 0 ≤ r ∧ PhaseBound hz hy r}

def PhaseNecessary : Prop :=
  ∀ n m : ℕ, 0 < n → plainBlocks Z B n m → PhaseBound hz hy ((m : ℝ) / n)

theorem phase_contains (nec : PhaseNecessary hz hy) :
    blockSlopes (plainBlocks Z B) ⊆ phaseRates hz hy := by
  rintro _ ⟨n,m,hn,t,rfl⟩
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),nec n m hn t⟩

theorem phase_zero (nec : PhaseNecessary hz hy) : (0 : ℝ) ∈ phaseRates hz hy := by
  have s := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  exact phase_contains hz hy nec ⟨1,0,one_pos,s.empty 1,by simp⟩

theorem phase_nonempty (nec : PhaseNecessary hz hy) : (phaseRates hz hy).Nonempty :=
  ⟨0, phase_zero hz hy nec⟩

theorem phase_closed (hm : HasMeet B) : IsClosed (phaseRates hz hy) :=
  isClosed_Ici.inter (bound_closed (hz := hz) (hy := hy) hm)

theorem phase_maximum (hm : HasMeet B) (nec : PhaseNecessary hz hy)
    (bd : BddAbove (phaseRates hz hy)) :
    IsGreatest (phaseRates hz hy) (sSup (phaseRates hz hy)) :=
  ⟨(phase_closed hz hy hm).csSup_mem (phase_nonempty hz hy nec) bd,
    fun _ t => le_csSup bd t⟩

variable [Nonempty G]
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B)

include hz hy hnz hny h₀ h₁ hm

theorem phase_bounded (nec : PhaseNecessary hz hy) (bd : BddAbove (phaseRates hz hy)) :
    IsLUB (blockSlopes (plainBlocks Z B)) (sSup (phaseRates hz hy)) ∧
      IsLUB (eventualRates (plainBlocks Z B)) (sSup (phaseRates hz hy)) ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 (sSup (phaseRates hz hy))) := by
  have v := phase_maximum hz hy hm nec bd
  exact strict_limit (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
    v.1.1 (fun _ t => v.2 (phase_contains hz hy nec t))
    (fun _ => rate_from_phase hz hy hnz hny h₀ h₁ hm v.1.2)

theorem phase_unbounded (nbd : ¬ BddAbove (phaseRates hz hy)) (r : ℝ) (hr : 0 ≤ r) :
    EventuallyFloor (plainBlocks Z B) r := by
  by_contra fail
  apply nbd
  refine ⟨r,fun x hx => le_of_not_gt fun lt => ?_⟩
  exact fail (rate_from_phase hz hy hnz hny h₀ h₁ hm hx.2 hr lt)

end ArcRates
#print axioms ArcRates.phaseRates
#print axioms ArcRates.PhaseNecessary
#print axioms ArcRates.phase_contains
#print axioms ArcRates.phase_zero
#print axioms ArcRates.phase_nonempty
#print axioms ArcRates.phase_closed
#print axioms ArcRates.phase_maximum
#print axioms ArcRates.phase_bounded
#print axioms ArcRates.phase_unbounded