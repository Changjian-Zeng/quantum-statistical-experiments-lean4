import LabelAffinity
import SubstateOutput

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily Real Filter
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {T : Type} [Fintype T] {X Y : States T} {R : ℝ}

theorem lower_shared_root (lo : lowerTables X.val.val Y.val.val 1)
    (i j : T) (h : X.val.val.val i = X.val.val.val j) (δ : ℝ) (hd : 0 < δ) :
    exp (-δ) ≤ root_agreement (Y.val.val.val i) (Y.val.val.val j) := by
  let : Nonempty T := ⟨i⟩
  obtain ⟨n,hn,Φ,e⟩ := ((eventually_gt_atTop (0:ℕ)).and (substate_output lo δ hd)).exists
  let Z := Φ.apply (tensorPowerMat (X.val.val.val i) n)
  have hz : IsQuantumState Z := by
    refine ⟨(e i).1.posSemidef,?_⟩
    unfold Z
    rw [Φ.apply_trace,tensorPowerMat_trace,X.property,one_pow]
  have a : Z ≤ exp (δ*n) • tensorPowerMat (Y.val.val.val i) n := (e i).2
  have b : Z ≤ exp (δ*n) • tensorPowerMat (Y.val.val.val j) n := by
    unfold Z
    rw [h]
    exact (e j).2
  let t := exp (δ*n)
  have p : 0 < t := exp_pos _
  have u := smul_le_smul_of_nonneg_left a (inv_pos.mpr p).le
  have v := smul_le_smul_of_nonneg_left b (inv_pos.mpr p).le
  rw [inv_smul_smul₀ p.ne'] at u v
  have q := root_common (hz.1.smul (inv_pos.mpr p).le) u v
  rw [trace_smul,hz.2,Complex.real_smul,mul_one,Complex.ofReal_re,
    root_power (states_valid Y i).1 (states_valid Y j).1] at q
  have z : t⁻¹ = exp (-δ)^n := by
    rw [← Real.exp_nat_mul,mul_neg,exp_neg,mul_comm]
  rw [z] at q
  exact le_of_not_gt fun lt => (pow_lt_pow_left₀ lt (root_trace _ _).1 hn.ne').not_ge q

theorem lower_respects_unit (lo : lowerTables X.val.val Y.val.val 1) : Respects X Y := by
  intro i j h
  apply root_identical (states_valid Y i) (states_valid Y j)
  by_contra! lt
  let q := root_agreement (Y.val.val.val i) (Y.val.val.val j)
  have p : 0 ≤ q := (root_trace _ _).1
  have s : q < 1 := lt
  have a : 0 < (q+1)/2 := by linarith
  have e := lower_shared_root lo i j h (-log ((q+1)/2))
    (neg_pos.mpr (Real.log_neg a (by linarith)))
  rw [neg_neg,exp_log a] at e
  exact (show q < (q+1)/2 by linarith).not_ge e

theorem lower_respects (lo : lowerTables X.val.val Y.val.val R) (hr : 0 < R) :
    Respects X Y := by
  obtain ⟨n,h⟩ := exists_nat_gt (1/R)
  have h' : ((1 : ℕ):ℝ) ≤ (n:ℝ)*R := by simpa using ((div_lt_iff₀ hr).mp h).le
  have e := lower_respects_unit (lower_powers lo h')
  intro i j hij
  have eq : tensorPowerMat (Y.val.val.val i) 1 = tensorPowerMat (Y.val.val.val j) 1 :=
    e i j (congrArg (fun M => tensorPowerMat M n) hij)
  ext u v : 1
  simpa only [tensorPowerMat_apply,Fintype.prod_unique] using
    congrArg (fun M => M (fun _ => u) (fun _ => v)) eq

end PacketSystems
