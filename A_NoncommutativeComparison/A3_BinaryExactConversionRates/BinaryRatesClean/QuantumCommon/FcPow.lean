import QuantumCommon.FcPowWords
import QuantumCommon.FcOne

/-! Reversible compression of private flags at every tensor power. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The compression channel depends only on the alphabet and word length. -/
theorem fcRows_power_compress (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ∃ T : CPTPMap (Fin n → I ⊕ Fin 2) ((Fin n → I) ⊕ Fin 2),
      ∀ (X : Fin 2 → Sq I) (p : Fin 2 → ℝ), (∀ i, IsQuantumState (X i)) →
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → ∀ i,
      T.apply (tensorPowerMat (fcRows X p i) n) =
        fcRows (fun j => tensorPowerMat (X j) n) (fun j => p j ^ n) i := by
  obtain ⟨T,ht⟩ := fcPow_read (fcPowV I n) fcPowV_iso fcPowLabel
  refine ⟨T,fun X p hx hp hu i => ?_⟩
  have ha := tensorPowerMat_isQuantumState (fcRows_state hx hp hu i) n
  have hb := tensorPowerMat_isQuantumState (hx i) n
  rw [ht _ _ i ha.1.1 (fcPow_intertwine X p i n) (fcPow_wrong X p i n)]
  rw [ha.2,trace_smul,hb.2]
  simp [fcRows]

/-- The unmarked isometry itself witnesses the required reverse domination. -/
theorem fcRows_power_embed (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ∃ T : CPTPMap (Fin n → I) (Fin n → I ⊕ Fin 2),
      (∀ A, T.apply A = fcPowV I n * A * (fcPowV I n)ᴴ) ∧
      ∀ (X : Fin 2 → Sq I) (p : Fin 2 → ℝ), (∀ i, IsQuantumState (X i)) →
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → ∀ i,
      LoewnerLE (((p i ^ n : ℝ) : ℂ) • T.apply (tensorPowerMat (X i) n))
        (tensorPowerMat (fcRows X p i) n) := by
  obtain ⟨T,ht⟩ := mean_push_channel (fcPowV I n) fcPowV_iso
  refine ⟨T,ht,fun X p hx hp hu i => ?_⟩
  have ha := tensorPowerMat_isQuantumState (fcRows_state hx hp hu i) n
  have he := fcPow_residual (fcPowV I n) fcPowV_iso ha.1.1 (fcPow_intertwine X p i n)
  unfold LoewnerLE
  rw [ht,← Matrix.smul_mul,← Matrix.mul_smul,← he]
  exact ha.1.mul_mul_conjTranspose_same _

variable {X : Fin 2 → Sq I} {p : Fin 2 → ℝ}

/-- Each direction uses a single channel for both rows. This includes the
empty word and all combinations of absent and certain flags. -/
theorem fcRows_power_exact (hx : ∀ i, IsQuantumState (X i)) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, p i ≤ 1) (n : ℕ) :
    Exact (fun i => tensorPowerMat (fcRows X p i) n)
      (fcRows (fun i => tensorPowerMat (X i) n) (fun i => p i ^ n)) ∧
    Exact (fcRows (fun i => tensorPowerMat (X i) n) (fun i => p i ^ n))
      (fun i => tensorPowerMat (fcRows X p i) n) := by
  obtain ⟨T,ht⟩ := fcRows_power_compress I n
  obtain ⟨S,_,hs⟩ := fcRows_power_embed I n
  refine ⟨⟨T,ht X p hx hp hu⟩,?_⟩
  apply (fcRows_exact_iff (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (fcRows_state hx hp hu i) n)
    (p := fun i => p i ^ n) (fun i => pow_nonneg (hp i) n)
    (fun i => pow_le_one₀ (hp i) (hu i))).mpr
  exact ⟨S,hs X p hx hp hu⟩

end QuantumCommon
