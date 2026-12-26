import SinglePinJensen

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open JointLift JointGrid
variable {X M H : Sq I} {A : Sq G} {s : ℝ} {Φ : CPTPMap G I}

theorem pin_recover_power (hm : M.PosDef) (id : Φ.apply 1 = M)
    (comm : M * X = X * M) (ha : A.PosSemidef) (hx : X.PosSemidef) (hu : s < 1)
    (eq : Φ.apply A = massPower M s * X) : Signed s (gauge s X) (gauge s A) := by
  obtain ⟨P,m,x,p,t,pm,px,em,ex⟩ := joint_spectrum hm hx comm
  have h (i : I) : Signed s (x i ^ ((1-s)⁻¹))
      (P i * Φ.apply (massPower A ((1-s)⁻¹))).trace.re := by
    have pp := atAngle_proj_pos (p.herm i) (p.idem i)
    have q := (dual_nonneg Φ pp.nonneg).posSemidef
    have pos := q.smul (inv_nonneg.mpr (pm i).le)
    have ev (T : Sq G) :
        ((m i)⁻¹ • meanDualApply Φ (P i) * T).trace.re =
        (m i)⁻¹ * (P i * Φ.apply T).trace.re := by
      rw [Matrix.smul_mul,Matrix.trace_smul,mean_dual_pairing,Complex.smul_re,smul_eq_mul]
    have norm : ((m i)⁻¹ • meanDualApply Φ (P i)).trace.re = 1 := by
      have b := ev 1
      rw [Matrix.mul_one,id,← em,(eval_pair p m i).1,Matrix.trace_smul _ (P i),Complex.smul_re,
        smul_eq_mul,t,mul_one,inv_mul_cancel₀ (pm i).ne'] at b
      exact b
    have g := (trace_average pos norm ha hu).scale (pm i).le
    rw [ev,ev,eq,← em,← ex,mass_power p pm,spectral_mul p,
      (eval_pair p _ i).1,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,t,mul_one,
      mul_inv_cancel_left₀ (pm i).ne'] at g
    have b : m i * ((m i)⁻¹ * (m i ^ s * x i)) ^ ((1-s)⁻¹) = x i ^ ((1-s)⁻¹) := by
      have q := sub_pos.mpr hu
      rw [← mul_assoc, mul_comm (m i)⁻¹, ← div_eq_mul_inv, ← rpow_sub_one (pm i).ne',
        mul_rpow (rpow_nonneg (pm i).le _) (px i),← rpow_mul (pm i).le,
        show (s-1)*(1-s)⁻¹ = -1 by field_simp; ring, rpow_neg_one,
        mul_inv_cancel_left₀ (pm i).ne']
    rwa [b] at g
  refine (signed_gauge_iff hx ha hu).mpr ?_
  have g : Signed s (∑ i, x i ^ ((1-s)⁻¹))
      (∑ i, (P i * Φ.apply (massPower A ((1-s)⁻¹))).trace.re) :=
    ⟨fun b => Finset.sum_le_sum fun i _ => (h i).1 b,
      fun b => Finset.sum_le_sum fun i _ => (h i).2 b⟩
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,p.total,
    Matrix.one_mul,Φ.apply_trace] at g
  rw [powSum,← ex,mass_eval p px,eval_unit_trace t]
  exact g


end PinnedRates
#print axioms PinnedRates.pin_recover_power