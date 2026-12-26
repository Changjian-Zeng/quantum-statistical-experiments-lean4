import QuantumCommon.MeanBlockMetric

/-! The alternating trajectory under a channel and its weighted adjoint
has nondecreasing first differences and bounded quadratic values.
This yields a contraction and an explicit residual estimate. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {R X : Sq I} {S Y : Sq J} {T : CPTPMap I J} {U : CPTPMap J I}

theorem mean_adjoint_flip (h : meanAdjoint T R S U) : meanAdjoint U S R T := by
  refine ⟨h.2.1,h.1,?_⟩
  intro Y X
  rw [mean_pair_comm R,← h.2.2,mean_pair_comm S]

theorem mean_interval_image (h : T.apply R = S) (hd : (R-X).PosSemidef) :
    (S - T.apply X).PosSemidef := by
  rw [← h,← T.apply_sub]
  exact T.apply_posSemidef hd

theorem mean_difference (h : meanAdjoint T R S U) (X : Sq I) :
    meanPair R (X-U.apply (T.apply X)) (X-U.apply (T.apply X)) =
      meanPair R X X + meanPair R (U.apply (T.apply X)) (U.apply (T.apply X)) -
        2 * meanPair S (T.apply X) (T.apply X) := by
  rw [mean_pair_polar,← h.2.2 X (T.apply X)]

theorem mean_convex_step (h : meanAdjoint T R S U) (hr : R.PosDef) (hx : X.PosSemidef) :
    2 * meanPair S (T.apply X) (T.apply X) ≤
      meanPair R X X + meanPair R (U.apply (T.apply X)) (U.apply (T.apply X)) := by
  have ht := (U.apply_posSemidef (T.apply_posSemidef hx)).1
  have he := mean_pair_pos hr (hx.1.sub ht)
  rw [mean_difference h] at he
  exact sub_nonneg.mp he

theorem mean_gain_bounded (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (n : ℕ) (hx : X.PosSemidef) (hd : (R-X).PosSemidef) :
    meanPair R X X + 2*n*(meanPair S (T.apply X) (T.apply X)-meanPair R X X)
      ≤ R.trace.re := by
  induction n generalizing X with
  | zero => simpa using mean_pair_bound hr hx hd
  | succ n ih =>
    have hy := T.apply_posSemidef hx
    have hz := U.apply_posSemidef hy
    have hz' := mean_interval_image h.2.1 (mean_interval_image h.1 hd)
    have h₀ := mean_convex_step h hr hx
    have h₁ := mean_convex_step (mean_adjoint_flip h) hs hy
    have h₂ := ih hz hz'
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    push_cast
    linarith only [h₀,h₂,mul_le_mul_of_nonneg_left h₀ hn,mul_le_mul_of_nonneg_left h₁ hn]

theorem mean_contraction (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.PosSemidef) (hd : (R-X).PosSemidef) :
    meanPair S (T.apply X) (T.apply X) ≤ meanPair R X X := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt ((R.trace.re - meanPair R X X) /
    (meanPair S (T.apply X) (T.apply X) - meanPair R X X))
  have a := (div_lt_iff₀ (sub_pos.mpr hh)).mp hn
  linarith only [a,mean_gain_bounded h hr hs n hx hd,
    mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_pos.mpr hh).le]

theorem mean_residual_bound (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.PosSemidef) (hd : (R-X).PosSemidef) :
    meanPair R (X-U.apply (T.apply X)) (X-U.apply (T.apply X)) ≤
      meanPair R X X - meanPair S (T.apply X) (T.apply X) := by
  rw [mean_difference h]
  linarith only [mean_contraction (mean_adjoint_flip h) hs hr (T.apply_posSemidef hx)
    (mean_interval_image h.1 hd)]

theorem mean_recovery_iff (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.PosSemidef) (hd : (R-X).PosSemidef) :
    U.apply (T.apply X) = X ↔
      meanPair S (T.apply X) (T.apply X) = meanPair R X X := by
  constructor
  · intro e
    rw [h.2.2,e]
  · intro e
    have hm := hx.1.sub (U.apply_posSemidef (T.apply_posSemidef hx)).1
    have hz := mean_residual_bound h hr hs hx hd
    rw [e,sub_self] at hz
    exact (sub_eq_zero.mp (mean_pair_zero hr hm
      (le_antisymm hz (mean_pair_pos hr hm)))).symm

end QuantumCommon
