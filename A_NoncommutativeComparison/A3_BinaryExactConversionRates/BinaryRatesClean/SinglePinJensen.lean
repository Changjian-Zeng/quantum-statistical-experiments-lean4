import SinglePinWitness
import MixPower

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

theorem pin_trace_spectral {P : I → Sq I} (m : I → ℝ) (X : Sq I) :
    (binEval P m * X).trace.re = ∑ j, m j * (P j * X).trace.re := by
  simp only [binEval, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Complex.re_sum,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem pin_trace_power (hm : M.PosDef) (hp : H.PosSemidef) (ht : H.trace.re = 1)
    (comm : M*H = H*M) (hx : X.PosSemidef) (hu : s < 1) :
    Signed s ((massPower M (s-1) * H * X).trace.re ^ ((1-s)⁻¹))
      (massPower M (-1) * H * massPower X ((1-s)⁻¹)).trace.re := by
  obtain ⟨P,m,h,p,t,pm,ph,em,eh⟩ := joint_spectrum hm hp comm
  have ht' : ∑ i, h i = 1 := by rw [← eval_unit_trace t, eh, ht]
  let x := fun i => (P i * X).trace.re
  have pp (i : I) := atAngle_proj_pos (p.herm i) (p.idem i)
  have px (i : I) := altTrace_nonneg (pp i) hx
  have j := rpow_average (w := h) (x := fun i => m i ^ (s-1) * x i) hu ph ht'
    (fun i => mul_nonneg (rpow_nonneg (pm i).le _) (px i))
  have f (a : ℝ) (U : Sq I) :
      (massPower M a * H * U).trace.re = ∑ i, h i * (m i ^ a * (P i * U).trace.re) := by
    rw [← em, ← eh, mass_power p pm, spectral_mul p, pin_trace_spectral]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [f,f]
  apply j.trans
  have e (i : I) : Signed s ((m i ^ (s-1) * x i)^((1-s)⁻¹))
      (m i ^ (-1:ℝ) * (P i * massPower X ((1-s)⁻¹)).trace.re) := by
    have q := sub_pos.mpr hu
    rw [mul_rpow (rpow_nonneg (pm i).le _) (px i),← rpow_mul (pm i).le,
      show (s-1)*(1-s)⁻¹ = -1 by field_simp; ring]
    exact (trace_average (pp i) (t i) hx hu).scale (rpow_nonneg (pm i).le _)
  exact ⟨fun h => Finset.sum_le_sum fun i _ => ((e i).scale (ph i)).1 h,
    fun h => Finset.sum_le_sum fun i _ => ((e i).scale (ph i)).2 h⟩

theorem pin_shrink_power (hm : M.PosDef) (id : Φ.apply 1 = M)
    (comm : ∀ T, M * Φ.apply T = Φ.apply T * M)
    (ha : A.PosSemidef) (hx : X.PosSemidef) (hu : s < 1)
    (pair : ∀ P, (P * A).trace = (massPower M (s-1) * Φ.apply P * X).trace) :
    Signed s (gauge s A) (gauge s X) := by
  obtain ⟨P,a,p,t,pa,ea⟩ := unit_spectrum ha
  have h (i : G) : Signed s (a i ^ ((1-s)⁻¹))
      (massPower M (-1) * Φ.apply (P i) * massPower X ((1-s)⁻¹)).trace.re := by
    have pp := atAngle_proj_pos (p.herm i) (p.idem i)
    have tt : (Φ.apply (P i)).trace.re = 1 := by rw [Φ.apply_trace, t]
    have g := pin_trace_power hm (Φ.apply_posSemidef pp) tt (comm _) hx hu
    rwa [← pair,← ea,(eval_pair p a i).1,Matrix.trace_smul,Complex.smul_re,
      smul_eq_mul,t,mul_one] at g
  have sm : ∑ i, Φ.apply (P i) = M := by
    rw [← id,← p.total]
    change ∑ i, Φ.toCPMap.toLinearMap (P i) = Φ.toCPMap.toLinearMap (∑ i, P i)
    rw [map_sum]
  have im : massPower M (-1) * M = 1 := by
    rw [← normal_square hm,Matrix.mul_assoc]
    exact mul_eq_one_comm.mp (mass_normal hm)
  refine (signed_gauge_iff ha hx hu).mpr ?_
  have g : Signed s (∑ i, a i ^ ((1-s)⁻¹))
      (∑ i, (massPower M (-1) * Φ.apply (P i) * massPower X ((1-s)⁻¹)).trace.re) :=
    ⟨fun b => Finset.sum_le_sum fun i _ => (h i).1 b,
      fun b => Finset.sum_le_sum fun i _ => (h i).2 b⟩
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, sm,
    im, Matrix.one_mul] at g
  rw [powSum,← ea,mass_eval p pa,eval_unit_trace t]
  exact g


end PinnedRates
#print axioms PinnedRates.pin_trace_spectral
#print axioms PinnedRates.pin_trace_power
#print axioms PinnedRates.pin_shrink_power