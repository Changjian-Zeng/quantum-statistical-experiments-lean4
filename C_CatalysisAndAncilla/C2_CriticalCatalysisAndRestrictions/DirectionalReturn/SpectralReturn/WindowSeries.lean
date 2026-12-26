import SpectralReturn.Core

noncomputable section
namespace SpectralReturn
open LatticeReturn AuxiliaryRadius Real Filter Topology
set_option maxHeartbeats 1200000

def gridIndex (q x : ℝ) : ℤ := nearest (-x/q)
def gridPhase (q x : ℝ) : ℝ := q * (gridIndex q x:ℝ) + x
def gridTail (q : ℝ) (k : ℤ) : ℝ := exp (q/4) * exp (-|(k:ℝ)| / (2/q))
def gridWeight (q r : ℝ) : ℝ := ∑' k : ℤ, psi (q * (k:ℝ) + r)

variable {q r : ℝ}

theorem grid_phase_bound (hq : 0 < q) (x : ℝ) : |gridPhase q x| ≤ q/2 := by
  have e : gridPhase q x = q * ((nearest (-x/q):ℝ) - (-x/q)) := by
    rw [mul_sub,mul_div_cancel₀ _ hq.ne',sub_neg_eq_add]
    rfl
  rw [e, abs_mul, abs_of_pos hq]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (nearest_error (-x/q)) hq.le

theorem grid_psi_pos (x : ℝ) : 0 < psi x := by unfold psi; positivity

theorem grid_psi_decay (x : ℝ) : psi x ≤ exp (-|x| / 2) := by
  rw [psi,neg_div,exp_neg (|x|/2),← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,neg_div]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem grid_psi_tail (hq : 0 < q) (hr : |r| ≤ q/2) (k : ℤ) :
    psi (q*(k:ℝ)+r) ≤ gridTail q k := by
  have h := abs_add_le (q * (k:ℝ) + r) (-r)
  rw [add_neg_cancel_right, abs_mul, abs_of_pos hq, abs_neg] at h
  refine (grid_psi_decay _).trans ?_
  rw [gridTail,← exp_add,exp_le_exp,
    show -|(k:ℝ)| / (2/q) = -(q*|(k:ℝ)|) / 2 by field_simp]
  linarith

theorem grid_tail_sum (hq : 0 < q) : Summable (gridTail q) :=
  (grid_sum (c:=2/q) (by positivity)).mul_left (exp (q/4))

theorem grid_weight_pos (hq : 0 < q) (hr : |r| ≤ q/2) : 0 < gridWeight q r := by
  have hs : Summable (fun k : ℤ => psi (q*(k:ℝ)+r)) :=
    .of_nonneg_of_le (fun _ => (grid_psi_pos _).le) (grid_psi_tail hq hr) (grid_tail_sum hq)
  exact hs.tsum_pos (fun _ => (grid_psi_pos _).le) 0 (grid_psi_pos _)

theorem smooth_series (E : Step) (q : ℝ) (n : ℕ) (x : ℝ) :
    √(n:ℝ) * smooth E q n x =
      ∑' k : ℤ, √(n:ℝ) * E.mass 0 n (gridIndex q x + k) * psi (q * (k:ℝ) + gridPhase q x) := by
  rw [smooth, Finset.mul_sum]
  symm
  let f := fun (w : Fin n → E.I) (k : ℤ) =>
    √(n:ℝ) * (if E.value w = gridIndex q x + k then ∏ j, E.p (w j) else 0) *
      psi (q * (k:ℝ) + gridPhase q x)
  have he : (fun k : ℤ => √(n:ℝ) * E.mass 0 n (gridIndex q x + k) *
      psi (q * (k:ℝ) + gridPhase q x)) = (fun k => ∑ w, f w k) := by
    funext k
    simp only [Step.mass,f,Finset.mul_sum,Finset.sum_mul,Step.prob_zero]
  rw [he]
  apply HasSum.tsum_eq
  apply hasSum_sum
  intro w _
  apply hasSum_ite_eq (E.value w-gridIndex q x) _ |>.congr_fun
  intro k
  dsimp [f]
  split_ifs with h s s
  · subst k
    rw [Int.cast_sub,gridPhase, show q * ((E.value w:ℝ) - (gridIndex q x:ℝ)) +
      (q * (gridIndex q x:ℝ) + x) = q * (E.value w:ℝ) + x by ring, mul_assoc]
  · omega
  · omega
  · ring

end SpectralReturn
