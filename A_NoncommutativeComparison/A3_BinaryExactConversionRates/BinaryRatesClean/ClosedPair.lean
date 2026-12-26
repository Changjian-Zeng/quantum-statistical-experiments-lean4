import BlockArc
import MeetEndpoint

noncomputable section
namespace ArcOrder
open Matrix QCert JointGrid CircleRead WordFixed SlopeForms TargetForms PeakForms
open CongruentForms QuantumCommon BlockDiagMemory ConsumerResolvent WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1900000

variable {I O L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O} [Fintype L]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) [Nonempty u.F] [Nonempty v.F]

theorem closed_pair_read (g : Exact Z B) (a : L → Fin 2) (s : L → ℝ)
    (i : PhaseLabel (Pairs L)) (p : ∀ l, 0 < s l) (h : ∀ l, s l ≤ 1)
    (q : 0 < pairOrder s (freq i)) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder s (freq i))
      (plusInput (sample u hz a s)) ≤
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder s (freq i))
      (plusInput (sample v hy a s)) := by
  have : Nonempty (plusInput (sample u hz a s)).D := ‹Nonempty u.F›
  have : Nonempty (plusInput (sample v hy a s)).D := ‹Nonempty v.F›
  have lp := pair_trace_pos (plusInput (sample u hz a s)) i _ q
  have rp := pair_trace_pos (plusInput (sample v hy a s)) i _ q
  apply power_loss lp rp q (Fintype.card I ^ 2) (Fintype.card I ^ 2 + Fintype.card O ^ 2)
  intro n
  obtain ⟨E,f,ne,K,card,hk,hb⟩ := small_map hz hy g n
  obtain ⟨x⟩ := charts_exist (WordFixed.compressed Z n)
  obtain ⟨y⟩ := charts_exist (WordFixed.compressed B n)
  have sx := (word_exact Z n).2.2 hz
  have sy := (word_exact B n).2.2 hy
  let J := meetKraus x y K
  have norm := (meet_kraus x y sx sy hk hb).2
  have dim := (meet_dim x).trans (card_pairClass I n)
  have t := pair_compare i (sample x sx a s) (sample y sy a s) J norm
    (fun l => sample_closed_push x y sx sy hk hb a s l (p l) (h l)) q
  have w := mul_le_mul_of_nonneg_right (loss_mono q dim card) (pow_nonneg rp.le n)
  rw [← pair_frame hz u x a s i q, ← pair_frame hy v y a s i q]
  rw [← pair_frame hy v y a s i q] at w
  exact t.trans w

theorem full_pair_slope {R : ℝ} (g : R ∈ blockSlopes (plainBlocks Z B))
    (a : L → Fin 2) (s : L → ℝ) (i : PhaseLabel (Pairs L))
    (p : ∀ l, 0 < s l) (h : ∀ l, s l ≤ 1) (q : 0 < pairOrder s (freq i)) :
    AtSlope R (TargetForms.overlap (readOp i) (partner i)) (pairOrder s (freq i))
      (plusInput (sample u hz a s)) (plusInput (sample v hy a s)) := by
  obtain ⟨n,m,hn,f,rfl⟩ := g
  have : Nonempty (blockChart u n).F := inferInstanceAs (Nonempty (Fin n → u.F))
  have : Nonempty (blockChart v m).F := inferInstanceAs (Nonempty (Fin m → v.F))
  have : Nonempty (plusInput (sample u hz a s)).D := ‹Nonempty u.F›
  have : Nonempty (plusInput (sample v hy a s)).D := ‹Nonempty v.F›
  have e := closed_pair_read (fcBlock_state hz n) (fcBlock_state hy m)
    (blockChart u n) (blockChart v m) f a s i p h q
  rw [sample_plus_tensor u hz, sample_plus_tensor v hy, pair_tensor_value _ _ _ _ q,
    pair_tensor_value _ _ _ _ q] at e
  exact ratio_log (pair_trace_pos _ i _ q) (pair_trace_pos _ i _ q) hn e

end ArcOrder
#print axioms ArcOrder.closed_pair_read
#print axioms ArcOrder.full_pair_slope
