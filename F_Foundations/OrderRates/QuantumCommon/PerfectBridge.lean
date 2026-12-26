import QuantumCommon.Choi
import QuantumCommon.WordPower
import QuantumCommon.BinaryPTP
import QuantumCommon.Operational

/-! Exact and one-sided approximate tests use a single channel on both
hypotheses. The approximate test retains the original trace-distance
coordinates, avoiding a change to the underlying metric. -/
noncomputable section
namespace QuantumCommon
open QCert BlockDiagMemory
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A common channel is equivalent to one trace-preserving linear map
with positive Choi matrix satisfying all the prescribed output equations. -/
theorem exact_iff_choi_rows {τ : Type} (X : τ → Sq I) (Y : τ → Sq J) :
    Exact X Y ↔ ∃ T : Sq I →ₗ[ℂ] Sq J, (∀ A, (T A).trace = A.trace) ∧
      (choiOnPairs T).PosSemidef ∧ ∀ i, T (X i) = Y i := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨ht, hc⟩ := (channel_iff_choi _).mp (kraus_channel Φ)
    exact ⟨Φ.toLinearMap, ht, hc, hΦ⟩
  · rintro ⟨T, ht, hc, hout⟩
    obtain ⟨Φ, _, hΦ⟩ := kraus_of_choi_psd T ht hc
    exact ⟨Φ, fun i => (hΦ _).trans (hout i)⟩

/-- The operational relation agrees at each pair of lengths, including
empty input and empty output. -/
theorem perfect_iff_plain (A B : Sq I) (C D : Sq J) (n m : ℕ) :
    perfect A B C D n m ↔ plainBlocks (binaryRows A B) (binaryRows C D) n m := by
  unfold plainBlocks
  rw [← word_exact_iff]
  constructor
  · rintro ⟨T, ht, ha, hb⟩
    obtain ⟨Φ, hΦ⟩ := (channel_iff_kraus T).mp ht
    refine ⟨Φ, fun i => ?_⟩
    rw [hΦ]
    fin_cases i
    · exact ha
    · exact hb
  · rintro ⟨Φ, hΦ⟩
    exact ⟨Φ.toLinearMap, kraus_channel Φ, hΦ 0, hΦ 1⟩

/-- Only the first output is allowed to deviate. The same Kraus family
must reproduce the second output exactly. -/
def imperfectKraus (δ : ℕ → ℝ) (n m : ℕ) : Prop :=
  ∃ Φ : CPTPMap (IxPow (Bit ⊕ Bit) n) (IxPow Bit m),
    Φ.apply (tpow leftS n) = tpow rightS m ∧
    ∃ hw : (Φ.apply (tpow leftR n)).IsHermitian,
      traceDist (Φ.apply (tpow leftR n)) (tpow rightR m) hw (tpow_pd rightR_valid.1 m).1 ≤ δ n

theorem imperfect_iff_kraus (δ : ℕ → ℝ) (n m : ℕ) :
    imperfect δ n m ↔ imperfectKraus δ n m := by
  constructor
  · rintro ⟨T, ht, hs, hw, hd⟩
    obtain ⟨Φ, hΦ⟩ := (channel_iff_kraus T).mp ht
    have he : Φ.toLinearMap = T := LinearMap.ext hΦ
    subst T
    exact ⟨Φ, hs, hw, hd⟩
  · rintro ⟨Φ, hs, hw, hd⟩
    exact ⟨Φ.toLinearMap, kraus_channel Φ, hs, hw, hd⟩

theorem imperfectKraus_approxOK {δ : ℕ → ℝ} {n m : ℕ}
    (h : imperfectKraus δ n m) : approxOK (δ n) n m := by
  obtain ⟨Φ, hs, hw, hd⟩ := h
  exact ⟨Φ.toLinearMap, (kraus_channel Φ).1, hs, hw, hd⟩

end QuantumCommon
