import NeighborhoodRate
import AnchorComparison

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {ι I J : Type} [Fintype ι] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J}

theorem weak_iff_free_rate [Nonempty ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) : WeakApprox X Y ↔ 1 ≤ freeRate X Y := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  let _ : Nonempty J := by
    by_contra e
    let _ : IsEmpty J := not_nonempty_iff.mp e
    have z : Y j = 0 := by ext i; exact isEmptyElim i
    exact zero_ne_one (by simpa only [z,trace_zero] using (hy j).2 : (0:ℂ) = 1)
  have ne : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : IsFaithfulState ((Fintype.card J : ℝ)⁻¹ • (1 : Sq J)) := by
    refine ⟨PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)),?_⟩
    rw [trace_smul,trace_one,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,inv_mul_cancel₀ ne]
  rw [weak_iff_target_rates hx hy hs,free_rate_line hx hy hs]

/-- A single dominating target row suffices at every extended rate. -/
theorem anchor_rate_line (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (j : ι)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    anchorRate X Y j = freeRate X Y ∧
    freeRate X Y = ⨅ t : Set.Ioo (0:ℝ) 1,
      asymptoticRateOf (plainBlocks X (resetRows Y j t)) := by
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨d,B,yb,back,hb,hd,hj⟩ := anchor_frame hy j hs
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have lo : (⨅ t : Set.Ioo (0:ℝ) 1, asymptoticRateOf (plainBlocks X (resetRows Y j t))) ≤
      anchorRate X Y j :=
    line_le_neighborhood X hy (hy j) (P := fun Z => Z j = Y j)
      (fun t _ => reset_rows_anchor Y j t)
  have mid : anchorRate X Y j ≤ freeRate X Y := neighborhood_le_free X Y _
  have hi : freeRate X Y ≤ ⨅ t : Set.Ioo (0:ℝ) 1,
      asymptoticRateOf (plainBlocks X (resetRows Y j t)) := by
    apply le_iInf
    intro t
    rw [mean_plain_rebase (exact_id X) (exact_id X) (reset_transport yb j t) (reset_transport back j t)]
    exact free_rate_bound hx (mixedRows_faithful hb hj t.2)
      (exact_trans yb (mixedRows_exact hb (hb j) t.2))
  exact ⟨le_antisymm mid (hi.trans lo),le_antisymm hi (lo.trans mid)⟩

theorem weak_iff_anchor_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (j : ι)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    WeakApprox X Y ↔ 1 ≤ anchorRate X Y j := by
  let _ : Nonempty ι := ⟨j⟩
  rw [(anchor_rate_line hx hy j hs).1,weak_iff_free_rate hx hy]

theorem common_threshold {h a b : ℕ} {A : Fin h → Sq (Fin a)} {B : Fin h → Sq (Fin b)}
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (s : SameRange B) (j : Fin h) :
    (1 ≤ asymptoticRateOf (plainBlocks A B) ↔ NearbyBlocks B j (JointReturn A)) ∧
    (1 < asymptoticRateOf (plainBlocks A B) → JointReturn A B) := by
  let _ : Nonempty (Fin h) := ⟨j⟩
  have hs := fun i => (s i j).le
  refine ⟨(threshold_rate_one ha hb).symm.trans
    ((common_target_weak_iff ha hb s).symm.trans (anchor_comparison ha hb j hs).2.1),fun p => ?_⟩
  have g := (strict_gain_rate ha hb).mpr p
  exact gain_joint ha hb g (common_target_strict_return ha hb s g)

end QuantumCommon
