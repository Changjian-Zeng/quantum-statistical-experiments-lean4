import FoldedRelative

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H K : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

theorem bounded_measurement [Nonempty I] {Z : I → Mat H} (hz : ∀ i, IsQuantumState (Z i))
    {ε : ℝ} (h : additive Z ε) :
    ∃ M : Test I H, ∀ i, error Z M i ≤ pairPeak Z + ε := by
  have : Nonempty (Test Bool H) := test_exists
  have : Nonempty (Test I H) := test_exists
  have hm : optimum worst (error Z) ≤ pairPeak Z + ε := by
    rw [peak_eq hz]
    exact shift_worst (error_nonneg hz) ((additive_iff hz).mp h).1
  apply separate_upper (compact_errors Z) (convex_errors Z) (x := fun _ => pairPeak Z + ε)
  intro w hw
  rw [weighted,← Finset.sum_mul,hw.2,one_mul]
  refine le_trans ?_ hm
  apply le_ciInf
  intro M
  refine (opt_le (weighted_agg hw.1) (error_nonneg hz) M).trans ?_
  calc
    _ ≤ ∑ i, w i * worst (error Z M) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range (error Z M)) i) (hw.1 i)
    _ = _ := by rw [← Finset.sum_mul,hw.2,one_mul]

set_option maxHeartbeats 800000 in
theorem one_channel [Nonempty I] {Z : I → Mat H} {Y : I → Mat K}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    {ε : ℝ} (h : additive Z ε) {k : ℕ} (hk : 1 ≤ k) :
    (∃ P : Restricted H K k, ∀ i, sim hz hy k P i ≤ pairPeak Z + ε) ∧
    (∀ P : Restricted H K k,
      pairPeak Z - optimum worst (error Y) - ε ≤ worst (sim hz hy k P)) ∧
    pairPeak Z - optimum worst (error Y) - ε ≤ optimum worst (sim hz hy k) ∧
    optimum worst (sim hz hy k) ≤ pairPeak Z + ε := by
  obtain ⟨M,hM⟩ := bounded_measurement hz h
  obtain ⟨P,hP⟩ := (simultaneous hz hy hk).1 M
  have hb := common_bounds hz hy hk h
  refine ⟨⟨P,fun i => (hP i).trans (hM i)⟩,fun N => ?_,hb⟩
  exact hb.1.trans (opt_le (X := sim hz hy k) worst_agg (fun N => loss_nonneg hz hy N.val) N)

variable {d n : ℕ} {X : I → Mat (Fin d)} (C : WordFold d n) (hx : ∀ i, IsQuantumState (X i))

def uniformThreshold (ε : ℝ) : Prop :=
  ∀ w, prior w → ∃ t : ℝ, 0 < t ∧ foldedDeviation C hx w t < 1/4 ∧
    lossCoefficient (foldedDeviation C hx w t) * pairSum (copies X n) w +
      foldTail (Fintype.card I) d n t ≤ ε

theorem uniform_folded (hc : 2 ≤ Fintype.card I) {ε : ℝ} (h : uniformThreshold C hx ε) :
    additive (copies X n) ε := by
  intro w hw
  obtain ⟨t,ht,he,hb⟩ := h w hw
  exact (folded_relative C hx w hw.1 hc ht he).trans hb

omit [Fintype I] [LinearOrder I] in
theorem input_copies (n : ℕ) (i : I) (hx' : ∀ j, IsQuantumState (X j)) :
    IsQuantumState (copies X n i) :=
  tensorPowerMat_isQuantumState (hx' i) n

theorem folded_simulation (hc : 2 ≤ Fintype.card I) {ε : ℝ} (h : uniformThreshold C hx ε) :
    shift (error (copies X n)) (aggregate (copies X n)) ε ∧
    shift (aggregate (copies X n)) (error (copies X n)) ε ∧
    (∃ M : Test I (Fin n → Fin d), ∀ i,
      error (copies X n) M i ≤ pairPeak (copies X n) + ε) ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (B : Type) [Fintype B] [DecidableEq B]
      (Y : I → Mat B) (hy : ∀ i, IsQuantumState (Y i)),
      let Z := copies X n
      let p := pairPeak Z
      let s := sim (fun i => input_copies n i hx) hy k
      (∃ P, ∀ i, s P i ≤ p + ε) ∧
      (∀ P, p - optimum worst (error Y) - ε ≤ worst (s P)) ∧
      p - optimum worst (error Y) - ε ≤ optimum worst s ∧
      optimum worst s ≤ p + ε := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hz := fun i => input_copies n i hx
  have a := uniform_folded C hx hc h
  obtain ⟨l,r⟩ := (additive_iff hz).mp a
  exact ⟨l,r,bounded_measurement hz a,fun _ hk _ _ _ _ hy => one_channel hz hy a hk⟩

end MultipleDecisions
