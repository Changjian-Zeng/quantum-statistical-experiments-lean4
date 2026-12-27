import CentralTargetRates

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open Real Filter Topology

theorem exp_power (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : x^m ≤ exp (m*x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) _

theorem exp_error {r q H C B A : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hH : 0 ≤ H) (hC : 1 ≤ C) (hB : 1 ≤ B) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    let m := ⌊r*n⌋₊
    let k := ⌊q*m⌋₊
    H^m * (C^n * √(B^m*e^k)) ≤ exp (-A*m) := by
  let d := A+H+2*C/r
  let z := 2*(|B|+2*|d|+1)/q
  have hz : 0 < z := by unfold z; positivity
  have ht : Tendsto (fun n : ℕ => ⌊r*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (Real.exp_pos (-z)))] with e he he'
  have he0 : 0 ≤ e := (show 0 < e from he).le
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ((tendsto_natCast_atTop_atTop.comp ht).const_mul_atTop hq).eventually
      (eventually_ge_atTop 2)] with n hn hq'
  let m := ⌊r*n⌋₊
  let k := ⌊q*m⌋₊
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hn)
  have hnr : n * C ≤ (2*C/r)*m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    have hnm : r*n ≤ 2*m := by linarith [show r*n < (m:ℝ) + 1 from Nat.lt_floor_add_one _]
    nlinarith [mul_le_mul_of_nonneg_right hnm (by linarith : 0 ≤ C)]
  have hk : q*m ≤ 2*(k:ℝ) := by
    change 2 ≤ q*(m:ℝ) at hq'
    linarith [show q*m < (k:ℝ) + 1 from Nat.lt_floor_add_one _]
  have hv : √(B^m*e^k) ≤ exp (-d*m) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    apply (mul_le_mul (exp_power B (by linarith) m)
      (pow_le_pow_left₀ he0 he'.le k) (by positivity) (Real.exp_pos _).le).trans
    rw [← Real.exp_nat_mul,← Real.exp_add,sq,← Real.exp_add,Real.exp_le_exp]
    have heq : z*q = 2*(|B|+2*|d|+1) := div_mul_cancel₀ _ hq.ne'
    have hb : B + 2*d ≤ |B|+2*|d|+1 := by linarith [le_abs_self B,le_abs_self d]
    linarith only [mul_le_mul_of_nonneg_right hk hz.le,congrArg (fun x : ℝ => x*m) heq,
      mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (m:ℝ))]
  apply (mul_le_mul (exp_power H hH m)
    (mul_le_mul (exp_power C (by linarith) n) hv (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold d
  linarith

theorem length_bound {δ : ℝ} (hd : 0 < δ) (h m : ℕ) :
    h * ⌊(δ/(h+1))*m⌋₊ ≤ ⌊δ*m⌋₊ + 1 := by
  apply Nat.le_succ_of_le
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg h)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end SupportCompletion
