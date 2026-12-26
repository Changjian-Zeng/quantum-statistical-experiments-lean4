import BinomialLog

noncomputable section
namespace BinomialRatio
open FactorialRemainder

def logModel (h i j : ℝ) :=
  (mainTerm i + mainTerm (h-i) - mainTerm j - mainTerm (h-j))/2

theorem constant_cancels (h i j C : ℝ) :
    ((mainTerm i + C) + (mainTerm (h-i) + C) -
      (mainTerm j + C) - (mainTerm (h-j) + C))/2 = logModel h i j := by
  unfold logModel
  ring

theorem model_gap {h i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) :
    Real.log (normFactor h i j) - logModel h i j =
      ((remainder i - remainder j) + (remainder (h-i) - remainder (h-j)))/2 := by
  rw [log_norm hi hj]
  simp only [logModel,remainder,Nat.cast_sub hi,Nat.cast_sub hj]
  ring

theorem model_smooth {h i j : ℝ} (li : 0 < i) (hi : i < h) (lj : 0 < j) (hj : j < h) :
    ContDiffAt ℝ ⊤ (fun x : ℝ × ℝ × ℝ => logModel x.1 x.2.1 x.2.2) (h,i,j) := by
  have a : 0 < h-i := sub_pos.mpr hi
  have b : 0 < h-j := sub_pos.mpr hj
  unfold logModel mainTerm
  fun_prop (disch := simp only; positivity)

theorem model_continuous {h i j : ℝ} (li : 0 < i) (hi : i < h) (lj : 0 < j) (hj : j < h) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => logModel x.1 x.2.1 x.2.2) (h,i,j) :=
  (model_smooth li hi lj hj).continuousAt

end BinomialRatio