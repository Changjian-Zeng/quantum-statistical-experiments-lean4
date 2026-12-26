import MixedTrace
import JoinedDeviation
import Writeback
import HarmonicControl
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {I A B : Type} [Fintype I] [LinearOrder I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {d n : ℕ} {X : I → Mat (Fin d)} {F : WordFold d n}
  {C K g ε t r E : ℝ} {w : I → ℝ} {T P : I → Mat (Fin F.size)}

theorem writeback_harmonic (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hb : pairBound hf C) (mo : HasMoment F) (hw : prior w)
    (W : Writeback X (foldedRows F X) T P w t r E A B)
    (sz : Fintype.card A ≤ Fintype.card I * F.size) :
    gramSum (W.Vᴴ * W.V) W.v ≤ ((Fintype.card I:ℝ)*F.size)^2 * exp (-C*n) := by
  have sl : SpectralList (foldedRows F X) w W.V W.g W.v := ⟨W.rows,W.pos,W.eigen⟩
  refine (harmonic_control hf hd hb mo hw sl).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast sz) 2) (exp_pos _).le

set_option maxHeartbeats 800000 in
theorem writeback_deviation (hf : ∀ i, IsFaithfulState (X i)) (cov : CoversIntersections F)
    (joint : JointRetained hf F C g ε) (hw : prior w) (he : 0 ≤ ε) :
    let t := exp (-(C+ε)*n)
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t
    ∀ (D : JointTable X (fun i => w i • foldedRows F X i) T t r), JointSpan D P →
      ∀ W : Writeback X (foldedRows F X) T P w t r E A B,
      joinedDeviation W.V W.U ^ 4 ≤ ((Fintype.card I:ℝ) + Fintype.card (Edge I))^4 *
        (F.size * exp (-g*n)) := by
  intro u R D s W
  have cm (i j : I) (hc : Commute (X i) (X j)) : Commute (R i) (R j) :=
    (cov I X (fun i => (hf i).isQuantumState) w u i j hc).2.1
  obtain ⟨_,hh,third,four⟩ := joint w hw ε he le_rfl
  have z : 0 ≤ (F.size:ℝ)*exp (-g*n) := by positivity
  apply joined_fourth W.rows W.edges z
  · intro i j ne
    rw [W.rest,W.rest]
    exact rest_cross s z hh i j ne
  · intro i p
    rw [W.rest,W.pair]
    exact rest_block s z cm third i p
  · intro p q ne
    rw [W.pair,W.pair]
    exact block_cross z cm four p q ne

end MultipleDecisions