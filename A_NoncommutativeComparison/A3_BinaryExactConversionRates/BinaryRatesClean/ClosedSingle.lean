import BlockArc
import MeetEndpoint

noncomputable section
namespace ArcOrder
open Matrix Filter Topology Set QuantumCommon QCert BlockDiagMemory WordFixed
open CircleRead PeakForms SlopeForms TargetForms JointGrid CongruentForms SingleSign
open CircleLimits ArcForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {I O L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype L] [DecidableEq L] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) [Nonempty u.F] [Nonempty v.F]

theorem full_single_read (f : Exact Z B) (a : L → Fin 2) (s : L → ℝ)
    (b : L) (i : PhaseLabel L) (t : s b < 0) (d : -1 < s b)
    (p : ∀ l, l ≠ b → 0 < s l) (h : ∀ l, l ≠ b → s l ≤ 1) :
    traceValue (partner i) (singleOrder b s (freq i)) (minusInput b (sample u hz a s)) ≤
      traceValue (partner i) (singleOrder b s (freq i)) (minusInput b (sample v hy a s)) := by
  have q := single_order_pos t p (freq_nn i)
  have : Nonempty (minusInput b (sample u hz a s)).D := ‹Nonempty u.F›
  have : Nonempty (minusInput b (sample v hy a s)).D := ‹Nonempty v.F›
  have lp := single_trace_pos (minusInput b (sample u hz a s)) i _ q
  have rp := single_trace_pos (minusInput b (sample v hy a s)) i _ q
  apply power_loss lp rp q (Fintype.card I ^ 2) (Fintype.card I ^ 2 + Fintype.card O ^ 2)
  intro n
  obtain ⟨E, fe, ne, K, card, hk, hb⟩ := small_map hz hy f n
  obtain ⟨x⟩ := charts_exist (WordFixed.compressed Z n)
  obtain ⟨y⟩ := charts_exist (WordFixed.compressed B n)
  have hx := (word_exact Z n).2.2 hz
  have hy' := (word_exact B n).2.2 hy
  have gram := (meet_kraus x y hx hy' hk hb).2
  have dim := (meet_dim x).trans (card_pairClass I n)
  have cmp := single_compare b i (sample x hx a s) (sample y hy' a s) (meetKraus x y K)
    (Nat.cast_pos.mpr (Fintype.card_pos (α := E))) gram
    (fun l e => sample_closed_push x y hx hy' hk hb a s l (p l e) (h l e))
    (sample_back x y hx hy' hk hb a s b t d) q
  have bound := mul_le_mul_of_nonneg_right (loss_mono q dim card) (pow_nonneg rp.le n)
  rw [← single_frame hz u x a s b i q, ← single_frame hy v y a s b i q]
  rw [← single_frame hy v y a s b i q, sq] at bound
  exact cmp.trans bound

theorem full_single_slope {R : ℝ} (g : R ∈ blockSlopes (plainBlocks Z B))
    (a : L → Fin 2) (s : L → ℝ) (b : L) (i : PhaseLabel L) (t : s b < 0)
    (d : -1 < s b) (p : ∀ l, l ≠ b → 0 < s l) (h : ∀ l, l ≠ b → s l ≤ 1) :
    AtSlope R (partner i) (singleOrder b s (freq i))
      (minusInput b (sample u hz a s)) (minusInput b (sample v hy a s)) := by
  obtain ⟨n, m, hn, f, rfl⟩ := g
  have : Nonempty (blockChart u n).F := inferInstanceAs (Nonempty (Fin n → u.F))
  have : Nonempty (blockChart v m).F := inferInstanceAs (Nonempty (Fin m → v.F))
  have : Nonempty (minusInput b (sample u hz a s)).D := ‹Nonempty u.F›
  have : Nonempty (minusInput b (sample v hy a s)).D := ‹Nonempty v.F›
  have q := single_order_pos t p (freq_nn i)
  have e := full_single_read (fcBlock_state hz n) (fcBlock_state hy m)
    (blockChart u n) (blockChart v m) f a s b i t d p h
  rw [sample_minus_tensor b u hz, sample_minus_tensor b v hy,
    single_tensor_value _ _ _ _ q, single_tensor_value _ _ _ _ q] at e
  exact ratio_log (single_trace_pos _ i _ q) (single_trace_pos _ i _ q) hn e

end ArcOrder
#print axioms ArcOrder.full_single_read
#print axioms ArcOrder.full_single_slope
