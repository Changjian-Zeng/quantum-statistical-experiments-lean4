import AnchorCompare

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {R : ℝ}

variable {L : Type} [Fintype L]

variable (u : Charts Z) (v : Charts B)

theorem anchor_read (p : HasAnchor Z) (g : Exact Z B)
    (s : L → ℝ) (d : ∀ l, 0 < s l) (f : ∀ l, s l < 1)
    (i : PhaseLabel (Pairs (Option L))) (q : 0 < pairOrder (anchorWeight s) (freq i)) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder (anchorWeight s) (freq i))
        (anchorInput v hy s) ≤
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder (anchorWeight s) (freq i))
        (anchorInput u hz s) := by
  have : Nonempty (anchorInput u hz s).D := anchor_nonempty hz u p
  have : Nonempty (anchorInput v hy s).D := anchor_nonempty hy v (anchor_exact hz p g)
  have lp := pair_trace_pos (anchorInput v hy s) i _ q
  have rp := pair_trace_pos (anchorInput u hz s) i _ q
  apply power_loss lp rp q (Fintype.card O ^ 2) (Fintype.card I ^ 2 + Fintype.card O ^ 2)
  intro n
  obtain ⟨E,t,ne,K,card,hk,hb⟩ := small_map hz hy g n
  obtain ⟨x⟩ := charts_exist (WordFixed.compressed Z n)
  obtain ⟨y⟩ := charts_exist (WordFixed.compressed B n)
  have dim := (meet_dim y).trans (card_pairClass O n)
  have a := anchor_compare ((word_exact Z n).2.2 hz) ((word_exact B n).2.2 hy)
    x y hk hb (anchor_compressed hz p n) s d f i q
  have w := mul_le_mul_of_nonneg_right (loss_mono q dim card) (pow_nonneg rp.le n)
  rw [← anchor_frame hy v y s i q, ← anchor_frame hz u x s i q]
  rw [← anchor_frame hz u x s i q] at w
  exact a.trans w

theorem anchor_slope (p : HasAnchor Z) (t : HasAnchor B)
    (g : R ∈ blockSlopes (plainBlocks Z B))
    (s : L → ℝ) (d : ∀ l, 0 < s l) (f : ∀ l, s l < 1)
    (i : PhaseLabel (Pairs (Option L))) (q : 0 < pairOrder (anchorWeight s) (freq i)) :
    R * Real.log (traceValue (TargetForms.overlap (readOp i) (partner i))
      (pairOrder (anchorWeight s) (freq i)) (anchorInput v hy s)) ≤
    Real.log (traceValue (TargetForms.overlap (readOp i) (partner i))
      (pairOrder (anchorWeight s) (freq i)) (anchorInput u hz s)) := by
  obtain ⟨n,m,hn,e,rfl⟩ := g
  have : Nonempty (anchorInput u hz s).D := anchor_nonempty hz u p
  have : Nonempty (anchorInput v hy s).D := anchor_nonempty hy v t
  have h := anchor_read (fcBlock_state hz n) (fcBlock_state hy m) (blockChart u n)
    (blockChart v m) (anchor_block hz p n) e s d f i q
  rw [anchor_tensor u hz, anchor_tensor v hy, pair_tensor_value _ _ _ _ q,
    pair_tensor_value _ _ _ _ q] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm _ (n:ℝ)]
  have a := (log_factor (pair_trace_pos _ i _ q) (pair_trace_pos _ i _ q) m n).mp h
  rwa [mul_neg,mul_neg,neg_le_neg_iff] at a

end ArcOrder
#print axioms ArcOrder.anchor_read
#print axioms ArcOrder.anchor_slope
