import QuantumSpectral.GramBlock
import QuantumSpectral.SphereEffect

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {S T : Set (Space m)}

theorem cubic_block (hs : StateFamily S) (ht : PositiveFamily T) (hn : 0 < n) (r : ℝ) :
    let D : ℝ := Nat.multichoose (m^2) n
    bestSuccess S T n r ≤ separateBest S T n r ∧
    separateBest S T n r ≤ D * bestSuccess S T n r ∧
    separateBest S T n r ≤ polySuccess S T n r ∧
    polySuccess S T n r ≤ D^2 * separateBest S T n r ∧
    polySuccess S T n r ≤ D^3 * bestSuccess S T n r := by
  let D : ℝ := Nat.multichoose (m^2) n
  obtain ⟨Z,hz⟩ := hs.1
  have he : ∃ X : Space m, sq X = 1 := by
    obtain ⟨X,hX⟩ := gram_root (hs.2 _ hz).1
    exact ⟨X,by rw [sq,Matrix.trace_mul_comm,hX,(hs.2 _ hz).2,Complex.one_re]⟩
  have k := common_gap hs ht n r
  have hd : 1 ≤ D := by
    apply (mul_le_mul_iff_left₀ (best_bounds hs ht n r).1).mp
    rw [one_mul]
    exact k.1.trans k.2
  have h := poly_block_bound (n := n) hs ht r hd (fun _ hf b =>
    sphere_cap he hn hd hf (fun _ hz => hf.subunit hn b hz))
  refine ⟨k.1,k.2,h.1,by rw [pow_two]; exact h.2,h.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left k.2 (mul_nonneg (zero_le_one.trans hd)
    (zero_le_one.trans hd))).trans_eq (by rw [← mul_assoc,← pow_two,← pow_succ])

theorem poly_limit (hs : StateFamily S) (ht : PositiveFamily T)
    {r : ℕ → ℝ} {R : ℝ} (hr : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => -Real.log (polySuccess S T n (r n)) / n) atTop
      (𝓝 (strongRate S T R)) := by
  have up := variable_rate hs ht hr
  have low := up.sub (polynomial_log_limit (4*m^2))
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := poly_block hs ht hn (r n)
    have a := (best_bounds hs ht n (r n)).1
    have b := Real.log_le_log (a.trans_le h.1) h.2
    rw [Real.log_mul (by positivity) a.ne'] at b
    change -Real.log (bestSuccess S T n (r n)) / n -
      Real.log (((n+1)^(4*m^2) : ℕ):ℝ) / n ≤ _
    rw [← sub_div,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (best_bounds hs ht n (r n)).1 (poly_block hs ht hn (r n)).1)) (Nat.cast_nonneg n)

end QuantumSpectral.Positive
