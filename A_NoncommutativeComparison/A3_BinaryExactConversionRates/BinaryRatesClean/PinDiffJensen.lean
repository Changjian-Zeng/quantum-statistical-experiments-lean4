import PinDiffRecovery
import SinglePinJensen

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

theorem diff_average (hp : H.PosSemidef) (ht : H.trace.re ≤ B) (hb : 0 < B)
    (hx : T.PosSemidef) (hu : s < 1) :
    Signed s ((B⁻¹ * (H * T).trace.re) ^ ((1-s)⁻¹))
      (B⁻¹ * (H * massPower T ((1-s)⁻¹)).trace.re) := by
  obtain ⟨Q,x,q,_,hv,e⟩ := unit_spectrum hx
  let v := fun i => B⁻¹ * (H * Q i).trace.re
  let w : Option I → ℝ := fun o => o.elim (1 - B⁻¹ * H.trace.re) v
  let y : Option I → ℝ := fun o => o.elim 0 x
  have w0 (i : Option I) : 0 ≤ w i := by
    cases i with
    | none => exact sub_nonneg.mpr ((inv_mul_le_iff₀ hb).2 (by rwa [mul_one]))
    | some j =>
      exact mul_nonneg (inv_nonneg.mpr hb.le) (altTrace_nonneg hp (atAngle_proj_pos (q.herm j) (q.idem j)))
  have w1 : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    simp only [w,Option.elim,v,← Finset.mul_sum,← Complex.re_sum, ← Matrix.trace_sum,
      ← Matrix.mul_sum, q.total, Matrix.mul_one,sub_add_cancel]
  have y0 (i : Option I) : 0 ≤ y i := by cases i with
    | none => exact le_rfl
    | some j => exact hv j
  have f (u : I → ℝ) : B⁻¹ * (H * binEval Q u).trace.re = ∑ i, v i * u i := by
    have g : (H * binEval Q u).trace.re = ∑ i, (H * Q i).trace.re * u i :=
      sub_eval_trace H Q id u
    rw [g,Finset.mul_sum]
    simp only [v,mul_assoc]
  have h := rpow_average hu w0 w1 y0
  simp only [Fintype.sum_option,w,Option.elim,y,mul_zero,zero_add,
    Real.zero_rpow (inv_pos.mpr (sub_pos.mpr hu)).ne'] at h
  rwa [← e, mass_eval q hv, f, f]

theorem diff_mass_positive (ht : T.PosSemidef) (r : ℝ) : (massPower T r).PosSemidef := by
  obtain ⟨P,x,p,_,hv,e⟩ := unit_spectrum ht
  rw [← e, mass_eval p hv]
  exact Matrix.posSemidef_sum _ fun i _ =>
    (atAngle_proj_pos (p.herm i) (p.idem i)).smul (rpow_nonneg (hv i) _)

theorem diff_trace_mono {U V : Sq I} (ht : T.PosSemidef) (h : U ≤ V) :
    (T * U).trace.re ≤ (T * V).trace.re := by
  have p := altTrace_nonneg ht (Matrix.le_iff.mp h)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at p
  exact sub_nonneg.mp p

def diffApply (K : E → Matrix O I ℂ) (T : Sq I) : Sq O := ∑ j, K j * T * (K j)ᴴ

def diffAdj (K : E → Matrix O I ℂ) (P : Sq O) : Sq I := ∑ j, (K j)ᴴ * P * K j

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem diffApply_pos (K : E → Matrix O I ℂ) (ht : T.PosSemidef) :
    (diffApply K T).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => ht.mul_mul_conjTranspose_same _

omit [Fintype I] [DecidableEq I] [DecidableEq O] in
theorem diffAdj_pos (K : E → Matrix O I ℂ) {P : Sq O} (hp : P.PosSemidef) :
    (diffAdj K P).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => hp.conjTranspose_mul_mul_same _

omit [DecidableEq I] [DecidableEq O] in
theorem diffAdj_trace (K : E → Matrix O I ℂ) (P : Sq O) (T : Sq I) :
    (diffAdj K P * T).trace = (P * diffApply K T).trace := by
  rw [diffAdj,diffApply,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end PinnedRates
#print axioms PinnedRates.diff_average
#print axioms PinnedRates.diff_mass_positive
#print axioms PinnedRates.diff_trace_mono
#print axioms PinnedRates.diffApply
#print axioms PinnedRates.diffAdj
#print axioms PinnedRates.diffApply_pos
#print axioms PinnedRates.diffAdj_pos
#print axioms PinnedRates.diffAdj_trace