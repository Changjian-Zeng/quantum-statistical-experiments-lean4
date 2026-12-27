import TangentOrder
import PacketWeights

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L I : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {D : Packet L → ℝ} {b : L} {X Y : L → Sq I}

open PacketSystems

def Gains (b : L) (D : Packet L → ℝ) (q : ℝ) := ∀ t : ℝ, 0 < t →
  D (scalarInput (fun i => log (anchorFactor b t i))) = t * log t * q

def margin (b : L) (t : ℝ) (i : L) := if i = b then 1 else exp t

omit [Fintype L] in
theorem margin_pos (b : L) (t : ℝ) (i : L) : 0 < margin b t i := by
  unfold margin
  split
  · exact one_pos
  exact exp_pos _

variable {q : ℝ}

omit [Fintype L] in
theorem Tangent.margin_value (r : Tangent b D) (g : Gains b D q) (hx : ∀ i, (X i).PosDef) (t : ℝ) :
    D (packetOf (fun i => margin b t i • X i) (fun i => (hx i).smul (margin_pos b t i))) =
      D (packetOf X hx) - t * (X b).trace.re * q := by
  have h := r.uniform (fun i => (hx i).smul (anchorFactor_pos b (exp_pos (-t)) i)) (exp_pos t)
  have e : packetOf (fun i => exp t • anchorFactor b (exp (-t)) i • X i)
      (fun i => ((hx i).smul (anchorFactor_pos b (exp_pos (-t)) i)).smul (exp_pos t)) =
      packetOf (fun i => margin b t i • X i) (fun i => (hx i).smul (margin_pos b t i)) := by
    unfold packetOf
    congr 1
    funext i
    rw [smul_smul]
    by_cases hi : i = b
    · simp [hi,anchorFactor,margin,← exp_add]
    simp [hi,anchorFactor,margin]
  rw [e,r.anchor hx (exp_pos (-t)),g _ (exp_pos _),log_exp,mul_add,← mul_assoc,← exp_add,
    add_neg_cancel,exp_zero,one_mul] at h
  rw [h]
  have a : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linear_combination - (t * (X b).trace.re * q) * a

omit [Fintype L] [DecidableEq L] in
theorem Tangent.fixed (r : Tangent b D) [Nonempty I] {B : Sq I} (h : B.PosDef) :
    D (packetOf (fun _ => B) (fun _ => h)) = 0 := by
  let a := B.trace.re
  have pa : 0 < a := (Complex.pos_iff.mp h.trace_pos).1
  have eq : B.trace = (a:ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp h.posSemidef.trace_nonneg).2.symm
  have ht : (exp (log a) • (1:Sq Unit)).trace = (a:ℂ) := by rw [exp_log pa,weight_trace]
  let Z := scalarInput (fun _ : L => log a)
  let X := packetOf (fun _ : L => B) (fun _ => h)
  have e : D Z = 0 := r.common (log a)
  rw [← e]
  exact le_antisymm (r.mono Z X (fixed_matrix_change pa ht eq h.posSemidef))
    (r.mono X Z (fixed_matrix_change pa eq ht (PosSemidef.one.smul (exp_pos _).le)))

theorem Tangent.flag (r : Tangent b D) (g : Gains b D q) (hq : 0 ≤ q)
    {F : L → Sq Unit} (hf : ∀ i, (F i).PosDef) {z : ℝ} (hz : 0 < z)
    (e : F b = z • (1:Sq Unit)) (p : ∀ i, i ≠ b → F i ≤ 1) :
    -q ≤ D (packetOf F hf) := by
  let U : L → Sq Unit := fun _ => 1
  have u : ∀ i, (U i).PosDef := fun _ => PosDef.one
  have v := r.background hf (fun i => (u i).smul (anchorFactor_pos b hz i))
    (by simp [anchorFactor,e,U]) (fun i hi => by simpa [U,anchorFactor,hi] using p i hi)
  have k : D (packetOf U u) = 0 := r.fixed PosDef.one
  rw [r.anchor u hz,k,mul_zero,zero_add,g _ hz] at v
  have one : (U b).trace.re = 1 := by simp [U]
  rw [one,one_mul] at v
  apply le_trans _ v
  have l := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv] at l
  have t := mul_le_mul_of_nonneg_left l hz.le
  rw [mul_sub,mul_inv_cancel₀ hz.ne',mul_one] at t
  simpa using mul_le_mul_of_nonneg_right (show -1 ≤ z * log z by linarith) hq

end OrderFamily
