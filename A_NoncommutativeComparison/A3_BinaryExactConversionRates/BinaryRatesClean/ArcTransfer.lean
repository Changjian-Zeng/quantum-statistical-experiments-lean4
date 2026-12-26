import ArcTests
import ArcSequence
import PairLimit

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

theorem arc_extend [DecidableEq L] [Nonempty L] {X Y : Packet L}
    [Nonempty X.D] [Nonempty Y.D] {w : L → ℝ} {R : ℝ} (z : ArcSigned w R X Y) :
    SignedRows realFamily w R X Y := by
  constructor
  · intro hw i hi
    change PhaseLabel (Pairs L) at i
    change ∀ l, 0 < pairMass (freq i) l at hi
    have q : 0 < pairOrder w (freq i) :=
      inv_pos.mpr (Finset.sum_pos (fun l _ => mul_pos (hw l) (hi l)) Finset.univ_nonempty)
    obtain ⟨k,hk,he,ht⟩ := step_sequence i
    have : Nonempty (plusInput X).D := ‹Nonempty X.D›
    have : Nonempty (plusInput Y).D := ‹Nonempty Y.D›
    have lx := ((pair_trace_limit (plusInput X) ht _ q).log
      (pair_trace_pos (plusInput X) i _ q).ne').neg
    have ly := ((pair_trace_limit (plusInput Y) ht _ q).log
      (pair_trace_pos (plusInput Y) i _ q).ne').neg
    apply le_of_tendsto_of_tendsto (ly.const_mul R) lx
    apply Eventually.of_forall
    intro n
    have g := z.1 hw (k n) (hk n) (by rw [he]; exact hi)
    rw [he] at g
    exact g
  · intro b hb hw i hi
    change PhaseLabel L at i
    change ∀ l, l ≠ b → 0 < freq i l at hi
    have q := single_order_pos hb hw (freq_nn i)
    obtain ⟨k,hk,he,ht⟩ := step_sequence i
    have : Nonempty (minusInput b X).D := ‹Nonempty X.D›
    have : Nonempty (minusInput b Y).D := ‹Nonempty Y.D›
    have lx := ((single_trace_limit (minusInput b X) ht _ q).log
      (single_trace_pos (minusInput b X) i _ q).ne').neg
    have ly := ((single_trace_limit (minusInput b Y) ht _ q).log
      (single_trace_pos (minusInput b Y) i _ q).ne').neg
    apply le_of_tendsto_of_tendsto (ly.const_mul R) lx
    apply Eventually.of_forall
    intro n
    have g := z.2 b hb hw (k n) (hk n) (by rw [he]; exact hi)
    rw [he] at g
    exact g

end CircleRead
#print axioms CircleRead.arc_extend
