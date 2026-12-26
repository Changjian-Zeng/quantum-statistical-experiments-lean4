import PairFrame
import PairCompare
import MeetSample
import SmallMap
import VanishLoss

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

open Real
variable {L : Type} [Fintype L] {n : ℕ}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) [Nonempty u.F] [Nonempty v.F]
    (g : Exact Z B) (a : L → Fin 2) (s : L → ℝ) (op : OpenPowers s)
include g op

theorem exact_pair_read (i : PhaseLabel (Pairs L))
    (pos : ∀ l, 0 < s l) (q : 0 < pairOrder s (freq i)) :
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
  have h := (word_exact Z n).2.2 hz
  have t := (word_exact B n).2.2 hy
  let J := meetKraus x y K
  have norm := (meet_kraus x y h t hk hb).2
  have dim := (meet_dim x).trans (card_pairClass I n)

  have p := pair_compare i (sample x h a s) (sample y t a s) J norm
    (fun l => sample_push x y h t hk hb a s l (pos l) (op l).2.1) q
  have w := mul_le_mul_of_nonneg_right (loss_mono q dim card) (pow_nonneg rp.le n)
  rw [← pair_frame hz u x a s i q, ← pair_frame hy v y a s i q]
  rw [← pair_frame hy v y a s i q] at w
  exact p.trans w

end ArcOrder
#print axioms ArcOrder.exact_pair_read
