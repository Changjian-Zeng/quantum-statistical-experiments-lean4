import QuantumCommon.AtAngleRead
import QuantumCommon.AtReturnTensor
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I α : Type} [Fintype I] [Fintype α] {M : Sq I}

omit [Fintype I] in
theorem atAngle_word_sum (E : α → Sq I) (n : ℕ) :
    tensorPowerMat (∑ i, E i) n =
      ∑ f : Fin n → α, jdInitialWord (fun j => E (f j)) := by
  classical
  ext x y : 1
  simp only [tensorPowerMat_apply, Matrix.sum_apply, jdInitialWord, Matrix.of_apply]
  exact Fintype.prod_sum (fun j i => E i (x j) (y j))

omit [Fintype α] in
theorem atAngle_word_eigen (E : α → Sq I) (v : α → ℝ)
    (he : ∀ i, M * E i = (v i:ℂ) • E i) {n : ℕ} (f : Fin n → α) :
    tensorPowerMat M n * jdInitialWord (fun j => E (f j)) =
      ((∏ j, v (f j) : ℝ):ℂ) • jdInitialWord (fun j => E (f j)) := by
  change jdInitialWord (fun _ : Fin n => M) * _ = _
  rw [jdInitial_word_mul, atReturn_scale]
  simp only [he]

theorem atAngle_rpow_prod (v : α → ℝ) (hv : ∀ i, 0 < v i) (t : ℝ) :
    (∏ i, v i)^t = ∏ i, (v i)^t := by
  classical
  have h (s : Finset α) : (∏ i ∈ s, v i)^t = ∏ i ∈ s, (v i)^t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow (hv i).le (Finset.prod_nonneg (fun j _ => (hv j).le)), ih]
  exact h _

theorem atAngle_power_tensor [DecidableEq I] (h : M.PosSemidef) (x : ℝ) (n : ℕ) :
    atAnglePower (tensorPowerMat M n) x = tensorPowerMat (atAnglePower M x) n := by
  classical
  obtain ⟨α,a,v,E,g,e⟩ := atAngle_power_spec h
  obtain ⟨β,b,w,F,q,u⟩ := atAngle_power_spec (tensorPowerMat_posSemidef h n)
  let S := ∑ i, E i
  have hs : (tensorPowerMat S n).IsHermitian := tensorPowerMat_isHermitian g.sumH n
  have hm : tensorPowerMat S n * tensorPowerMat M n = tensorPowerMat M n := by
    rw [tensorPowerMat_mul,show S * M = M from g.support]
  have hL := q.eval_support_right hs hm x
  have hR : tensorPowerMat (atAngleEval v E x) n * tensorPowerMat S n =
      tensorPowerMat (atAngleEval v E x) n := by
    rw [tensorPowerMat_mul,show atAngleEval v E x * S = _ from g.eval_support_right g.sumH g.support x]
  rw [e,u,← hL,← hR]
  unfold S
  rw [atAngle_word_sum,Matrix.mul_sum,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [q.eval_left (Finset.prod_pos (fun j _ => g.pos (f j))) (atAngle_word_eigen E v g.eig f),
    atAngle_word_eigen E (fun i => v i ^ (x/2)) (fun i => g.eval_left (g.pos i) (g.eig i) x) f,
    atAngle_rpow_prod (fun j => v (f j)) (fun j => g.pos (f j))]

end QuantumCommon
