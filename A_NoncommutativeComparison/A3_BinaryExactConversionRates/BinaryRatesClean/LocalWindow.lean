import GridWindow
import Boundary14
noncomputable section
namespace WindowBridge
open Real ConsumerShift ConsumerGrid Grid15
set_option maxHeartbeats 1200000

variable {h ε : ℝ} {N : ℕ} {s p S : ℤ → ℝ}

theorem cumulative (hc : ∀ j, S (j+1) = S j + p j) (j : ℤ) (m : ℕ) :
    S (j+m) = S j + ∑ i : Fin m, p (j + (i.val : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, hc, ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

theorem slope_span (hd : ∀ j, s (j+1) ≤ s j ∧ s j - ε ≤ s (j+1))
    (j : ℤ) (i : ℕ) : s (j+i) ≤ s j ∧ s j - i*ε ≤ s (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [← add_assoc]
    exact ⟨(hd _).1.trans ih.1, by linarith [(hd (j+i)).2, ih.2]⟩

theorem product_span (hh : 0 < h) (he : 0 ≤ ε)
    (hs : ∀ j, s j ∈ Set.Icc (-1:ℝ) 1)
    (hd : ∀ j, s (j+1) ≤ s j ∧ s j - ε ≤ s (j+1))
    (hp : ∀ j, 0 < p j) (hr : ∀ j, p (j+1) = p j * exp (h*s j))
    (j : ℤ) (i : ℕ) (hi : i ≤ N) :
    p (j+i) ≤ p j * exp (i*(h*s j)) ∧
    p j * exp (i*(h*s j)) ≤ p (j+i) * exp (i*(h*N*ε)) ∧
    p j * exp (-(i:ℝ)*h) ≤ p (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    obtain ⟨u,v,w⟩ := ih hi'
    obtain ⟨a,b⟩ := slope_span hd j i
    have c : h*s j ≤ h*s (j+i) + h*N*ε := by
      have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi') he
      nlinarith only [mul_le_mul_of_nonneg_left (show s j ≤ s (j+i) + N*ε by linarith) hh.le]
    push_cast
    rw [← add_assoc, hr, add_mul, one_mul, exp_add, add_mul, one_mul, exp_add,
      neg_add, add_mul, neg_one_mul, exp_add]
    refine ⟨?_,?_,?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul u (exp_le_exp.mpr (mul_le_mul_of_nonneg_left a hh.le))
        (exp_pos _).le (mul_pos (hp _) (exp_pos _)).le
    · have r := mul_le_mul v (exp_le_exp.mpr c) (exp_pos _).le (mul_pos (hp _) (exp_pos _)).le
      rw [exp_add] at r
      convert r using 1 <;> ring
    · rw [← mul_assoc]
      exact mul_le_mul w (exp_le_exp.mpr (by nlinarith [(hs (j+i)).1]))
        (exp_pos _).le (hp _).le

theorem local_window (hh : 0 < h) (hN : 0 < N) (he : 0 ≤ ε)
    (hsmall : exp (h*N^2*ε) ≤ 1 + exp (-2*h*N)/N)
    (hs : ∀ j, s j ∈ Set.Icc (-1:ℝ) 1)
    (hd : ∀ j, s (j+1) ≤ s j ∧ s j - ε ≤ s (j+1))
    (hp : ∀ j, 0 < p j) (hr : ∀ j, p (j+1) = p j * exp (h*s j))
    (hc : ∀ j, S (j+1) = S j + p j) : Window h N s p S := by
  intro j m hm
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast hm
  have endL : p j * exp (-(N:ℝ)*h) ≤ p (j+m) :=
    le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (hp j).le)
      (product_span hh he hs hd hp hr j m hm).2.2
  have point (i : Fin m) :
      p (j+i.val) ≤ p j * exp (h*s j)^i.val ∧
      p j * exp (h*s j)^i.val ≤ p (j+i.val) + p (j+m)/N := by
    have hi := i.isLt.le.trans hm
    have hi' : (i.val:ℝ) ≤ N := by exact_mod_cast hi
    obtain ⟨u,v,_⟩ := product_span hh he hs hd hp hr j i.val hi
    rw [← exp_nat_mul]
    refine ⟨u, v.trans ?_⟩
    have aux : (i.val:ℝ) * (h*N*ε) ≤ h*N^2*ε := by
      convert mul_le_mul_of_nonneg_right hi' (show 0 ≤ h*N*ε by positivity) using 1
      ring
    have ub : p (j+i.val) ≤ p j * exp (N*h) := by
      apply u.trans
      apply mul_le_mul_of_nonneg_left _ (hp j).le
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hi' hh.le,
        mul_le_mul_of_nonneg_left (hs j).2 (show 0 ≤ (i.val:ℝ)*h by positivity)]
    apply (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr aux).trans hsmall) (hp _).le).trans
    rw [mul_add, mul_one, ← mul_div_assoc]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hn.le
    apply (mul_le_mul_of_nonneg_right ub (exp_pos _).le).trans
    rw [mul_assoc, ← exp_add, show (N:ℝ)*h + -2*h*N = -(N:ℝ)*h by ring]
    exact endL
  rw [ratio_audit _ hh, Finset.mul_sum, hc, cumulative hc]
  constructor
  · exact add_le_add_right (Finset.sum_le_sum fun i _ => (point i).1) _
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => (point i).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [add_assoc]
    apply add_le_add_right
    apply hsum.trans
    apply add_le_add_right
    exact (mul_le_mul_of_nonneg_right hm' (div_nonneg (hp _).le hn.le)).trans
      (by rw [mul_div_cancel₀ _ hn.ne'])

theorem missing_increment :
    ¬ Window 1 1 (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
  intro w
  have e := (w 0 1 le_rfl).2
  norm_num [moment] at e

end WindowBridge
#print axioms WindowBridge.cumulative
#print axioms WindowBridge.slope_span
#print axioms WindowBridge.product_span
#print axioms WindowBridge.local_window
#print axioms WindowBridge.missing_increment
