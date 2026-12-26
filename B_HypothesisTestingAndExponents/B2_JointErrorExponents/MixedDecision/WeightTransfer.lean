import QuantumBinaryLower
import RelativeRate
import FoldedDecay
import Mathlib.Basic.Real.Pointwise

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] {w : I → ℝ}

theorem optimum_weight_scale {U : Type} (T : U → I → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (v : I → ℝ) : optimum (weighted (fun i => m * v i)) T = m * optimum (weighted v) T := by
  rw [optimum,optimum, Real.mul_iInf_of_nonneg hm]
  refine iInf_congr fun t => ?_
  simp only [weighted, Finset.mul_sum, mul_assoc]

variable [LinearOrder I] {H : Type} [Fintype H] [DecidableEq H]

theorem pair_weight_scale (X : I → Mat H) {m : ℝ} (hm : 0 ≤ m) (v : I → ℝ) :
    pairSum X (fun i => m * v i) = m * pairSum X v := by
  unfold pairSum
  simp only [optimum_weight_scale _ hm,Finset.mul_sum]

theorem remove_normalization [Nonempty I] (X : I → Mat H) {a b : ℝ}
    (h : ∀ v : I → ℝ, prior v →
      |optimum (weighted v) (error X) - pairSum X v| ≤ a * pairSum X v + b)
    (hw : ∀ i, 0 < w i) :
    |optimum (weighted w) (error X) - pairSum X w| ≤
      a * pairSum X w + (∑ i, w i)*b := by
  let m := ∑ i, w i
  let v := fun i => w i / m
  have p : 0 < m := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have q : prior v := ⟨fun i => (div_pos (hw i) p).le, by
    rw [show (∑ i, v i) = m/m from (Finset.sum_div ..).symm, div_self p.ne']⟩
  have e : (fun i => m * v i) = w := funext fun i => mul_div_cancel₀ _ p.ne'
  have g := mul_le_mul_of_nonneg_left (h v q) p.le
  rw [← abs_of_pos p, ← abs_mul] at g
  rw [mul_sub,mul_add,abs_of_pos p,mul_left_comm m a,← optimum_weight_scale _ p.le,
    ← pair_weight_scale _ p.le,e] at g
  exact g

omit [LinearOrder I] in
theorem total_weight_bound {v : ℕ → I → ℝ} (hv : slow v) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (∑ i, v n i) ≤ (Fintype.card I : ℝ) * exp (d*n) := by
  filter_upwards [slow_bounds hv hd] with n hn
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hn i).2)

theorem absorb_two_terms {C r : ℝ} (hr : 0 < r) (m : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ S T : ℝ, exp (-(C+r/4)*n) ≤ S →
      T ≤ m * exp ((r/4)*n) →
      exp (-r*n) * S + T * exp (-(C+r)*n) ≤ exp (-(r/4)*n) * S := by
  have a := absorb (a := r) (b := r/4) (c := 1) (m := 1/2)
    (by linarith) (by norm_num)
  have b := absorb (a := C+3*r/4) (b := C+r/2) (c := m) (m := 1/2)
    (by linarith) (by norm_num)
  filter_upwards [a,b] with n ha hb S T hs ht
  have s := ((exp_pos _).trans_le hs).le
  have l : exp (-r*n) * S ≤ (1/2) * exp (-(r/4)*n) * S := by
    rw [one_mul] at ha
    exact mul_le_mul_of_nonneg_right ha s
  have t : T * exp (-(C+r)*n) ≤ (1/2) * exp (-(r/4)*n) * S := by
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [mul_assoc,← exp_add,mul_assoc,← exp_add]
    rw [show r/4*(n:ℝ)+ -(C+r)*n = -(C+3*r/4)*n by ring,
      show -(r/4)*(n:ℝ)+ -(C+r/4)*n = -(C+r/2)*n by ring]
    exact hb
  linarith

end MultipleDecisions
