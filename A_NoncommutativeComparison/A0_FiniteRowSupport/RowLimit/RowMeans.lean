import ListSpectrum

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

structure Weights (T : Type) [Fintype T] where
  w : T → ℝ
  pos : ∀ i, 0 ≤ w i
  norm : ∑ i, w i = 1

def present (w : Weights T) (x : T → ℝ) : Prop := ∀ i, w.w i ≠ 0 → 0 < x i

def meanLog (w : Weights T) (x : T → ℝ) : ℝ := ∑ i, w.w i * Real.log (x i)

def ratio (w : Weights T) (x y : T → ℝ) : ℝ := ∑ i, w.w i * (x i / y i)

theorem mean_product {w : Weights T} {x y : T → ℝ} (hx : present w x) (hy : present w y) :
    meanLog w (fun i => x i * y i) = meanLog w x + meanLog w y := by
  unfold meanLog
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w.w i = 0
  · simp [h]
  rw [Real.log_mul (hx i h).ne' (hy i h).ne',mul_add]

theorem ratio_pos (w : Weights T) {x y : T → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) : 0 ≤ ratio w x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (w.pos _) (div_nonneg (hx _) (hy _))

theorem tangent (a b : ℝ) :
    Real.exp b * (1 + (a - b)) ≤ Real.exp a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [add_comm (a-b),← Real.exp_add,add_sub_cancel] at h
  exact h

theorem mean_ratio {w : Weights T} {x y : T → ℝ} (hx : present w x) (hy : present w y) :
    Real.exp (meanLog w x - meanLog w y) ≤ ratio w x y := by
  let t := meanLog w x - meanLog w y
  calc
    _ = ∑ i, Real.exp t * (w.w i + (w.w i * Real.log (x i) -
        w.w i * Real.log (y i) - w.w i * t)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_sub_distrib,← Finset.sum_mul,w.norm]
      simp [t,meanLog]
    _ ≤ ratio w x y := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : w.w i = 0
      · simp [h]
      have e := mul_le_mul_of_nonneg_left
        (tangent (Real.log (x i / y i)) t) (w.pos i)
      rw [Real.exp_log (div_pos (hx i h) (hy i h)),Real.log_div
        (hx i h).ne' (hy i h).ne'] at e
      exact le_trans (le_of_eq (by ring)) e

def column (X : Table T) (a : X.I) := fun i => X.row i a

theorem ratio_sum (w : Weights T) (X Y : Table T) (K : Y.I → X.I → ℝ)
    (r : ∀ t b, ∑ a, K b a * X.row t a = Y.row t b)
    (b : Y.I) (hy : present w (column Y b)) :
    ∑ a, K b a * ratio w (column X a) (column Y b) = 1 := by
  simp only [ratio,column,Finset.mul_sum]
  rw [Finset.sum_comm,← w.norm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (K b _) (w.w i),← mul_div_assoc]
  rw [← Finset.sum_div,← Finset.mul_sum,r,mul_div_assoc]
  by_cases h : w.w i = 0
  · simp [h]
  rw [div_self (show Y.row i b ≠ 0 from (hy i h).ne'),mul_one]

end RowSpectrum

#print axioms RowSpectrum.Weights
#print axioms RowSpectrum.present
#print axioms RowSpectrum.meanLog
#print axioms RowSpectrum.ratio
#print axioms RowSpectrum.mean_product
#print axioms RowSpectrum.ratio_pos
#print axioms RowSpectrum.tangent
#print axioms RowSpectrum.mean_ratio
#print axioms RowSpectrum.column
#print axioms RowSpectrum.ratio_sum
