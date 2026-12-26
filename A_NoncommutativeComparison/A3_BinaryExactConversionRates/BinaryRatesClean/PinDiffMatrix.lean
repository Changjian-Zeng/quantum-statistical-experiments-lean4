import PinDiffJensen

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

theorem diff_power (ht : T.PosSemidef) (hu : s < 1) (hb : 0 < B)
    (row : diffApply K 1 ≤ B • (1:Sq O))
    (col : 0 < s → diffAdj K 1 ≤ A • (1:Sq I))
    (neg : s < 0 → A • (1:Sq I) ≤ diffAdj K 1) :
    Signed s (powSum s (B⁻¹ • diffApply K T)) (B⁻¹ * A * powSum s T) := by
  have ha := diffApply_pos K ht
  obtain ⟨P,x,p,t,px,ex⟩ := unit_spectrum ha
  let U := massPower T ((1-s)⁻¹)
  have pu : U.PosSemidef := diff_mass_positive ht _
  have h (i : O) : Signed s ((B⁻¹ * x i) ^ ((1-s)⁻¹))
      (B⁻¹ * (P i * diffApply K U).trace.re) := by
    have pp := atAngle_proj_pos (p.herm i) (p.idem i)
    have b : (diffAdj K (P i)).trace.re ≤ B := by
      rw [← Matrix.mul_one (diffAdj K (P i)),diffAdj_trace]
      refine (diff_trace_mono pp row).trans ?_
      rw [Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,t,mul_one]
    have k := diff_average (diffAdj_pos K pp) b hb ht hu
    rw [diffAdj_trace,diffAdj_trace,← ex,(eval_pair p x i).1,Matrix.trace_smul,
      Complex.smul_re,smul_eq_mul,t,mul_one] at k
    exact k
  have g : Signed s (∑ i, (B⁻¹ * x i) ^ ((1-s)⁻¹))
      (∑ i, B⁻¹ * (P i * diffApply K U).trace.re) :=
    ⟨fun b => Finset.sum_le_sum fun i _ => (h i).1 b,
      fun b => Finset.sum_le_sum fun i _ => (h i).2 b⟩
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, p.total,
    ← diffAdj_trace, Matrix.trace_mul_comm] at g
  have l : (∑ i, (B⁻¹ * x i) ^ ((1-s)⁻¹)) = powSum s (B⁻¹ • diffApply K T) := by
    rw [powSum_scale ha (inv_nonneg.mpr hb.le),powSum,← ex,mass_eval p px,eval_unit_trace t,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_rpow (inv_nonneg.mpr hb.le) (px i)
  rw [l] at g
  apply g.trans
  have d : Signed s (U * diffAdj K 1).trace.re (U * (A • (1:Sq I))).trace.re :=
    ⟨fun k => diff_trace_mono pu (col k),fun k => diff_trace_mono pu (neg k)⟩
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at d
  rw [mul_assoc]
  exact d.scale (inv_nonneg.mpr hb.le)

theorem diff_gauge (ht : T.PosSemidef) (hu : s < 1)
    (row : diffApply K 1 ≤ exp b • (1:Sq O))
    (col : 0 < s → diffAdj K 1 ≤ exp a • (1:Sq I))
    (neg : s < 0 → exp a • (1:Sq I) ≤ diffAdj K 1)
    (cost : Signed s ((1-s)*a+s*b) (s*t)) :
    Signed s (exp (-s*t) * gauge s (diffApply K T)) (gauge s T) := by
  let D := diffApply K T
  have pd := diffApply_pos K ht
  have g := diff_power ht hu (exp_pos b) row col neg
  have k := sub_pos.mpr hu
  have hl := powSum_nonneg (pd.smul (inv_nonneg.mpr (exp_pos b).le)) s
  have hr := mul_nonneg (mul_nonneg (inv_nonneg.mpr (exp_pos b).le) (exp_pos a).le)
    (powSum_nonneg ht s)
  have e : Signed s ((powSum s ((exp b)⁻¹ • D)) ^ (1-s))
      (((exp b)⁻¹ * exp a * powSum s T) ^ (1-s)) :=
    ⟨fun u => rpow_le_rpow hl (g.1 u) k.le, fun u => rpow_le_rpow hr (g.2 u) k.le⟩
  rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr (exp_pos b).le) (exp_pos a).le)
    (powSum_nonneg ht s),← Real.exp_neg,← Real.exp_add,← Real.exp_mul] at e
  have f {U : Type} [Fintype U] [DecidableEq U] (H : Sq U) :
      (powSum s H) ^ (1-s) = gauge s H := by rw [powSum,JointGrid.gauge,one_div,inv_inv]
  rw [f,f,gauge_scale (exp_pos _).le pd hu] at e
  have y := e.scale (exp_pos (-((-b+a)*(1-s)))).le
  rw [← mul_assoc, ← mul_assoc,← Real.exp_add,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    one_mul] at y
  refine Signed.trans ?_ y
  rw [mul_comm (exp _) (gauge s D),mul_comm (exp _) (gauge s D)]
  apply Signed.scale _ (gauge_nonneg pd _)
  exact ⟨fun u => exp_le_exp.mpr (by linarith [cost.1 u]),
    fun u => exp_le_exp.mpr (by linarith [cost.2 u])⟩

end PinnedRates
#print axioms PinnedRates.diff_power
#print axioms PinnedRates.diff_gauge