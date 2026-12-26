import SingleWeighted

noncomputable section
namespace ArcOrder
open Matrix QCert JointGrid CircleRead CircleLimits SphereCalculus WordFixed PeakForms SlopeForms
open CongruentForms QuantumCommon BlockDiagMemory RegularBridge WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2400000

variable {L I : Type} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
    {Z : Fin 2 → Sq I}

theorem single_frame {n : ℕ} (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z)
    (v : Charts (WordFixed.compressed Z n)) (a : L → Fin 2) (s : L → ℝ) (b : L)
    (i : PhaseLabel L) (hq : 0 < singleOrder b s (freq i)) :
    traceValue (partner i) (singleOrder b s (freq i))
      (minusInput b (sample v ((word_exact Z n).2.2 hz) a s)) =
    traceValue (partner i) (singleOrder b s (freq i))
      (minusInput b (sample u hz a s)) ^ n := by
  rw [← single_tensor_value i _ n _ hq, ← sample_minus_tensor]
  let X := minusInput b (sample (blockChart u n) (fcBlock_state hz n) a s)
  let Y := minusInput b (sample v ((word_exact Z n).2.2 hz) a s)
  let q := singleOrder b s (freq i)
  symm
  refine congrArg Complex.re (frame_preserve hz u v
    (M := massPower (partner i X) q) (N := massPower (partner i Y) q) ?_)
  intro R m hm e
  have h (l : L) :
      (show Sq (Fin n → u.F) from (blockChart u n).form (a l) (s l)) * meetColumn u v R =
        exp (-s l * log m) • (meetColumn u v R * v.form (a l) (s l)) := by
    rw [tensor_form u hz]
    exact form_column hz ((word_exact Z n).2.2 hz) u v hm e (a l) (s l)
  have link := partner_weighted i X Y (meetColumn u v R) (single_shift s b m)
    (single_shift_link (blockChart u n) v (fcBlock_state hz n) ((word_exact Z n).2.2 hz)
      a s b (meetColumn u v R) h)
  exact mass_weighted (read_pos (reflect i) X) (read_pos (reflect i) Y)
    hm (single_shift_order s b m i hq) link

end ArcOrder
#print axioms ArcOrder.single_frame
