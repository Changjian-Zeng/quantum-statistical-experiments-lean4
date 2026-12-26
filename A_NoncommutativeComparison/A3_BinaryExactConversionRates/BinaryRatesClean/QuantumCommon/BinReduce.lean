import QuantumCommon.BinFlagFixed

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open BlockDiagMemory QCert
open scoped Kronecker
set_option maxHeartbeats 1500000
variable {I G H D L : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {C : Fin 2 → Sq L}
  {n m : ℕ} {E : Sq I} {c q : ℝ}

/-- The compressed input and output may live on unrelated spaces.
The uncompressed input, including the auxiliary, supplies the weak row.
Repair is performed before decoding, on the entire joint state. -/
theorem binReduce {A Z : Sq H} {B W : Sq D} (j : ℕ)
    (hx : ∀ i, IsQuantumState (X i)) (hb : IsQuantumState B)
    (hC : IsQuantumState (C 0))
    (he : BinaryEffect E) (heZ : (E*X 1).trace = 0) (heX : (E*X 0).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hc : 1 ≤ c) (hj : q^j ≤ 1/c)
    (pre : Exact (fun i => tensorPowerMat (X i) n) ![A,Z])
    (post : Exact ![B,W] (fun i => tensorPowerMat (Y i) m))
    (T : CPTPMap (H × L) (D × L))
    (hz : T.apply (Z ⊗ₖ C 1) = W ⊗ₖ C 1)
    (hdom : LoewnerLE (T.apply (A ⊗ₖ C 0)) ((c:ℂ) • (B ⊗ₖ C 0))) :
    fixedBlocks X Y C (n+j) m := by
  have h : Exact (fun i : Fin 2 => ![A,Z] i ⊗ₖ C i)
      ![T.apply (A ⊗ₖ C 0), W ⊗ₖ C 1] := by
    refine ⟨T, fun i => ?_⟩
    fin_cases i
    · rfl
    · exact hz
  have weak := exact_trans (exact_kron pre (exact_id C)) h
  have ha : IsQuantumState (T.apply (A ⊗ₖ C 0)) := by
    obtain ⟨U,hU⟩ := id weak
    rw [show T.apply (A ⊗ₖ C 0) = U.apply (tensorPowerMat (X 0) n ⊗ₖ C 0) from (hU 0).symm]
    have hs := binFlag_state n (hx 0) hC
    exact ⟨U.apply_posSemidef hs.1, (U.apply_trace _).trans hs.2⟩
  have hb' : IsQuantumState (B ⊗ₖ C 0) := by
    refine ⟨hb.1.kronecker hC.1, ?_⟩
    rw [trace_kronecker, hb.2, hC.2, one_mul]
  have r := binFlag_apply j (hx 0) (hx 1) he heZ heX hq hu hc hj ha hb' hdom weak
  have p : Exact ![B ⊗ₖ C 0, W ⊗ₖ C 1] (fun i => tensorPowerMat (Y i) m ⊗ₖ C i) := by
    obtain ⟨P,hP⟩ := exact_kron post (exact_id C)
    refine ⟨P, fun i => ?_⟩
    fin_cases i
    · exact hP 0
    · exact hP 1
  obtain ⟨Φ,hΦ⟩ := exact_trans r p
  refine ⟨relabel (binFlagSplit I L n j) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only
  rw [binFlagSplit_eq]
  fin_cases i
  · rw [relabel_apply]
    exact hΦ 0
  · rw [relabel_apply]
    exact hΦ 1

end QuantumCommon
