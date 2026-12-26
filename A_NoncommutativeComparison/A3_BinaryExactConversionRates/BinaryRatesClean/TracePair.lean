import DimensionBound

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid PeakForms SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder

variable {L : Type} [Fintype L] {g : Packet L → ℝ} {v : L → ℝ}
    {M : ∀ X : Packet L, Sq X.D}

theorem trace_pair (r : Ordinary v g) (m : Compatible M) (X Y : Packet L)
    (h : g X * traceValue M (∑ i, v i) Y ≤ 2 * (g Y * traceValue M (∑ i, v i) X)) :
    (symRadius v g X ^ (∑ i, v i)) * topValue M (∑ i, v i) Y ≤
      (2 * ((Fintype.card X.D : ℝ) * (Fintype.card Y.D : ℝ))) *
        (symRadius v g Y ^ (∑ i, v i) * topValue M (∑ i, v i) X) := by
  have a := peak_model r
  have b := matrix_peak r.degree (trace_law r.degree m) (fun W => (m.pos W).posSemidef)
  have lower := mul_le_mul (a.lower X) (b.lower Y) (b.nonneg Y) (eval_nonneg a.eval X)
  have upper := mul_le_mul (a.upper Y) (b.upper X) (eval_nonneg b.eval X)
    (mul_nonneg (Nat.cast_nonneg _) (a.nonneg Y))
  refine ((lower.trans h).trans (mul_le_mul_of_nonneg_left upper (by norm_num))).trans_eq ?_
  unfold spectralValue
  ring

end ExteriorPowers

#print axioms ExteriorPowers.trace_pair
