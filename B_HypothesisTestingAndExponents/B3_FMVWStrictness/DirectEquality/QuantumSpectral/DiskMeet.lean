import QuantumSpectral.MeetData
import QuantumSpectral.MeetProjectionNorm
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius
variable {P Q R A Y X : Space d} {c s ε : ℝ} {f g : Space d → ℂ}

theorem meet_line (hf : Poly f) (X Y : Space d) :
    Differentiable ℂ (fun z : ℂ => f (X + z • Y)) := by
  induction hf with
  | const a => exact differentiable_const _
  | entry i j =>
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem meet_disk (rh : Rᴴ = R) (ri : R*R=R) (ar : A*R=R) (ra : R*A=R)
    (dec : ∀ Z, ‖A*Z-R*Z‖ ≤ s*‖Z‖) (hy : ‖Y‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖*s ≤ 1) : ‖R*Y + z • (A*Y-R*Y)‖ ≤ 1 := by
  let D := (1-R)*Y
  let Z := R*Y + z • (A*Y-R*Y)
  have h1 : R*Z = R*Y := by
    unfold Z
    rw [Matrix.mul_add,← Matrix.mul_assoc,ri,Matrix.mul_smul,Matrix.mul_sub,
      ← Matrix.mul_assoc,ra,← Matrix.mul_assoc,ri,sub_self,smul_zero,add_zero]
  have h2 : (1-R)*Z = z • (A*Y-R*Y) := by
    rw [Matrix.sub_mul,Matrix.one_mul,h1]
    exact add_sub_cancel_left _ _
  have h3 : A*D-R*D = A*Y-R*Y := by
    unfold D
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,← Matrix.mul_assoc A,ar,
      Matrix.mul_sub,← Matrix.mul_assoc R,ri,sub_self,sub_zero]
  have h4 : ‖(1-R)*Z‖ ≤ ‖D‖ := by
    rw [h2,norm_smul,← h3]
    refine (mul_le_mul_of_nonneg_left (dec D) (norm_nonneg z)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  have e := orthogonal_sq_sum rh ri Z
  rw [h1] at e
  have le := pow_le_pow_left₀ (norm_nonneg _) h4 2
  unfold D at le
  change ‖Z‖ ≤ 1
  nlinarith only [e,le,orthogonal_sq_sum rh ri Y,hy,norm_nonneg Y]

theorem meet_schwarz (rh : Rᴴ = R) (ri : R*R=R) (ar : A*R=R) (ra : R*A=R)
    (dec : ∀ Z, ‖A*Z-R*Z‖ ≤ s*‖Z‖) (hy : ‖Y‖ ≤ 1)
    (sp : 0 < s) (su : s ≤ 1) (hf : Poly f)
    (hb : ∀ Z, ‖Z‖ ≤ 1 → ‖f Z‖ ≤ ε) :
    ‖f (A*Y) - f (R*Y)‖ ≤ 2*ε*s := by
  let k := fun z : ℂ => f (R*Y + z • (A*Y-R*Y))
  have bd {z} (hz : ‖z‖ * s ≤ 1) : dist (k z) (k 0) ≤ 2*ε := by
    have l := hb _ (meet_disk rh ri ar ra dec hy hz)
    have r := hb (R*Y) ((orthogonal_norm_le rh ri _).trans hy)
    rw [dist_eq_norm_sub]
    refine (norm_sub_le _ _).trans ?_
    simpa only [k,zero_smul,add_zero,two_mul] using add_le_add l r
  have t : dist (k 1) (k 0) ≤ 2*ε*s := by
    rcases su.eq_or_lt with e|e
    · rw [e,mul_one]; exact bd (by simp [e])
    have hm : MapsTo k (Metric.ball 0 (1/s)) (Metric.closedBall (k 0) (2*ε)) := by
      intro z hz
      rw [Metric.mem_ball,dist_zero_right] at hz
      exact Metric.mem_closedBall.mpr (bd ((lt_div_iff₀ sp).mp hz).le)
    have d : Differentiable ℂ k := meet_line hf _ _
    have hz : (1:ℂ) ∈ Metric.ball 0 (1/s) := by
      rw [Metric.mem_ball,dist_zero_right,norm_one,lt_div_iff₀ sp,one_mul]
      exact e
    have b := Complex.dist_le_div_mul_dist_of_mapsTo_ball d.differentiableOn hm hz
    simpa only [dist_zero_right,norm_one,mul_one,one_div,div_inv_eq_mul] using b
  simpa only [dist_eq_norm_sub,k,one_smul,zero_smul,add_zero,add_sub_cancel] using t

end QuantumSpectral
