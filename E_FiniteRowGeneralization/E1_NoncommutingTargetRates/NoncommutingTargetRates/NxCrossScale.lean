import NxCrossEffect

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n k l : ℕ} {r a : ℝ} {T I D : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D} {A B : Set T}
local notation "W" => Fin m → D
local notation "R" => Fin n → I

open Real

theorem cross_scale (hr : 0 < r) {z : ℝ} (hz : 0 < z) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 1 ≤ ⌊r*n⌋₊ → 3 * exp (-a*⌊r*n⌋₊) < z^n := by
  let b := 2*|log z|/r
  refine ⟨|b|+10,by positivity,fun n hn => ?_⟩
  let m := ⌊r*n⌋₊
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast hn
  have h₁ : r*n ≤ 2*(m:ℝ) := by
    have ht : r*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₂ : -b*m ≤ n*log z := by
    have h : n*|log z| ≤ b*m := by
      unfold b
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (log z))]
    linarith only [h,mul_le_mul_of_nonneg_left (neg_abs_le (log z)) (Nat.cast_nonneg n)]
  have h₃ : exp (-b*m) ≤ z^n := by
    exact (exp_le_exp.mpr h₂).trans_eq (by rw [exp_nat_mul,exp_log hz])
  exact (mul_lt_mul_of_pos_right (by norm_num : (3:ℝ) < 10) (exp_pos _)).trans_le
    ((exp_margin b le_rfl m hn).trans h₃)

theorem cross_width (h : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, 2 * (h * (⌊δ*m⌋₊+1)) < m := by
  let δ := 1/(4*((h:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_gt_atTop (4*h)] with m hm
  have he : 4*(h:ℝ) < m := by exact_mod_cast hm
  have hv : 4*(h:ℝ)*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have ht : 2*((h:ℝ)*(⌊δ*m⌋₊+1)) < m := by
    have hu := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ δ*m))
      (Nat.cast_nonneg (α := ℝ) h)
    linarith only [hu,he,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg m)]
  exact_mod_cast ht

end NoncommutingTargetRates
