import QuantumCommon.BinarySelect
import QuantumCommon.SignedRecognize
import QuantumCommon.SupportChannel
import QuantumCommon.CalibReports
import QuantumCommon.SpanMerge
import QuantumCommon.SpanConst
import QuantumCommon.SpanCriterion

/-! Positive exact conversion rates of finite quantum experiments. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

/-- All three support tests suffice for exact preparation on a finite block.
Equal rows are first merged. Each binary branch acts on a fresh copy. -/
theorem prepare_of_tests (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ht : SupportTests X Y) : Prepared X Y := by
  apply prepared_of_injective_case hx hy ht
  intro σ _ _ P Q hp hq ht' hi
  obtain ⟨F,hf,hs,hF⟩ := reserve_rows hp ht'.2.2
  obtain ⟨p,hsel,hlim,hsub,_⟩ := recognize_rows hp hi (binary_select hp)
  exact prepare_from_reports hq hf hs hF (prepared_constant hp) p hsel hlim
    (fun t n i hne => ht'.2.1 t i (hsub t n i hne))

theorem prepared_iff_tests (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    Prepared X Y ↔ SupportTests X Y := by
  refine ⟨?_, prepare_of_tests hx hy⟩
  rintro ⟨n,_,hn⟩
  exact block_support_tests (fun i => (hx i).1) hn

theorem floor_positive_iff_tests (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    (∃ r : ℝ, 0 < r ∧ EventuallyFloor (plainBlocks X Y) r) ↔ SupportTests X Y := by
  rw [← positive_iff_floor (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)),
    positive_iff_one (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)),
    ← prepared_iff_tests hx hy]
  simp only [plain_one_iff, Prepared]

/-- The third test can be replaced by a single mixed-product span test. -/
theorem prepared_span_iff [Nonempty ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hh : 2 ≤ Fintype.card τ) :
    Prepared X Y ↔
      (∀ i j, X i = X j → Y i = Y j) ∧
      (∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
        LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) ∧
      (1 : Matrix (Fin (2 * Fintype.card τ - 2) → ι) (Fin (2 * Fintype.card τ - 2) → ι) ℂ) ∈
        RowSpan (fun i => tensorPowerMat (X i) (2 * Fintype.card τ - 2)) Y := by
  have hn (i : τ) : X i ≠ 0 := by
    intro h
    have htr := (hx i).2
    rw [h,Matrix.trace_zero] at htr
    exact zero_ne_one htr
  rw [prepared_iff_tests hx hy, rowSpan_fixed_iff X Y hn hh]
  rfl

open CatalystCenterPetz
variable {h a b : ℕ} {P : Experiment h a} {Q : Experiment h b}

/-- Native extended rate, with no faithfulness, injectivity or common support assumption. -/
theorem rate_positive_iff_tests (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    0 < unassistedAsymptoticRate P Q ↔ SupportTests P Q := by
  rw [ordinary_positive_iff hp hq]
  exact prepared_iff_tests ((center_valid_iff P).mp hp) ((center_valid_iff Q).mp hq)

theorem rate_zero_iff_failed_test (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    unassistedAsymptoticRate P Q = 0 ↔ ¬ SupportTests P Q := by
  rw [← rate_positive_iff_tests hp hq, not_lt]
  exact ⟨fun he => he.le,fun hle => le_antisymm hle bot_le⟩

end QuantumCommon
