import QuantumCommon.Positive
import QuantumCommon.KrausRange
import QuantumCommon.TensorRange
import QuantumCommon.RowGeometry

/-! Necessary tests for strictly positive exact conversion rates. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder

variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

/-- One common channel forces the equality, inclusion and intersection tests.
The input block can have any length. -/
theorem block_support_tests (hx : ∀ i, (X i).PosSemidef) {n : ℕ}
    (h : Exact (fun i => tensorPowerMat (X i) n) Y) : SupportTests X Y := by
  obtain ⟨Φ, hΦ⟩ := h
  change ∀ i, Φ.apply (tensorPowerMat (X i) n) = Y i at hΦ
  have hp (i : τ) := tensorPowerMat_posSemidef (hx i) n
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [← hΦ i, ← hΦ j, hij]
  · intro i j hij
    rw [← hΦ i, ← hΦ j]
    exact channel_range_mono Φ (hp i) (hp j) (tensor_range_mono hij n)
  · rintro S T ⟨v,w,hv,hw,hvw⟩
    have hn : star (wordVec v n) ⬝ᵥ wordVec w n ≠ 0 := by
      rw [wordVec_dot]
      exact pow_ne_zero n hvw
    obtain ⟨k,hk⟩ := kraus_pair Φ hn
    refine ⟨_, _, ?_, ?_, hk⟩
    · intro i hi
      rw [← hΦ i]
      exact kraus_mem_range Φ (hp i) k (wordVec_mem (hv i hi) n)
    · intro i hi
      rw [← hΦ i]
      exact kraus_mem_range Φ (hp i) k (wordVec_mem (hw i hi) n)

open CatalystCenterPetz
variable {h a b : ℕ} {P : Experiment h a} {Q : Experiment h b}

theorem ordinary_positive_iff (hx : IsValidExperiment P) (hy : IsValidExperiment Q) :
    0 < unassistedAsymptoticRate P Q ↔
      ∃ n : ℕ, 0 < n ∧ Exact (fun i => tensorPowerMat (P i) n) Q := by
  rw [plain_rate_native, positive_iff_one (plain_native_stable P Q hx hy)]
  simp only [plain_one_iff]

theorem positive_support_tests (hx : IsValidExperiment P) (hy : IsValidExperiment Q)
    (hr : 0 < unassistedAsymptoticRate P Q) : SupportTests P Q := by
  obtain ⟨_,_,ha⟩ := (ordinary_positive_iff hx hy).mp hr
  exact block_support_tests (fun i => ((center_valid_iff P).mp hx i).1) ha

theorem rate_zero_of_failed_test (hx : IsValidExperiment P) (hy : IsValidExperiment Q)
    (hf : ¬ SupportTests P Q) : unassistedAsymptoticRate P Q = 0 := by
  exact le_antisymm (le_of_not_gt (fun hp => hf (positive_support_tests hx hy hp))) bot_le

end QuantumCommon
