import QuantumSpectral.StrongUniform

namespace QuantumSpectral

open Set Filter Topology

variable {m : ℕ} {S T : Set (Space m)} {r : ℕ → ℝ} {R : ℝ}
variable {F : ℕ → Set (Space m)} {a d : ℕ}

theorem block_rate_lipschitz (hs : StateFamily S) (ht : StateFamily T) (n : ℕ) (u v : ℝ) :
    |(-Real.log (bestSuccess S T n u) / n) - (-Real.log (bestSuccess S T n v) / n)| ≤
      |u-v| := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have bound (x y : ℝ) :
      -Real.log (bestSuccess S T n x) / n - (-Real.log (bestSuccess S T n y) / n) ≤
        |x-y| := by
    rcases le_total x y with h | h
    · have e := Real.log_le_log (best_bounds hs ht n y).1
        (best_restrict hs ht hs (Subset.refl S) (Subset.refl T) n h)
      exact (sub_nonpos.mpr (div_le_div_of_nonneg_right (neg_le_neg e) hn'.le)).trans
        (abs_nonneg _)
    · have b := (best_bounds hs ht n y).1
      have e := Real.log_le_log (mul_pos (Real.exp_pos _) b) (best_shift hs ht n h)
      rw [Real.log_mul (Real.exp_pos _).ne' b.ne', Real.log_exp] at e
      rw [abs_of_nonneg (sub_nonneg.mpr h), ← sub_div, div_le_iff₀ hn']
      linarith
  have lo := bound v u
  rw [abs_sub_comm v u] at lo
  exact abs_le.mpr ⟨by linarith, bound u v⟩

theorem variable_rate (hs : StateFamily S) (ht : StateFamily T) (hr : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => -Real.log (bestSuccess S T n (r n)) / n) atTop
      (𝓝 (strongRate S T R)) := by
  have full := rate_tendsto hs ht R
  have err := (hr.sub (tendsto_const_nhds (x := R))).abs
  rw [sub_self, abs_zero] at err
  have lo := full.sub err
  have hi := full.add err
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) (fun n => ?_)
  · have h := (abs_le.mp (block_rate_lipschitz hs ht n (r n) R)).1
    change -Real.log (bestSuccess S T n R) / n - |r n - R| ≤
      -Real.log (bestSuccess S T n (r n)) / n
    linarith only [h]
  · exact sub_le_iff_le_add'.mp (abs_le.mp (block_rate_lipschitz hs ht n (r n) R)).2

theorem variable_sample_rate (hs : StateFamily S) (ht : StateFamily T) (ha : 0 < a)
    (hf : ∀ n, TestSample T (F n) n (a*(n+1)^d)) (hr : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => -Real.log (bestSuccess S (F n) n (r n)) / n) atTop
      (𝓝 (strongRate S T R)) := by
  have full := variable_rate hs ht hr
  have lin := (tendsto_const_nhds (x := Real.log (a:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have low := full.sub (lin.add (polynomial_log_limit d))
  rw [zero_add, sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low full (fun n => ?_) (fun n => ?_)
  · have h := (sample_error hs ht (d := a*(n+1)^d) (by positivity) (hf n) (r n)).2
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h
    change -Real.log (bestSuccess S T n (r n)) / n -
      (Real.log (a:ℝ) / n + Real.log (((n+1)^d : ℕ):ℝ) / n) ≤ _
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · have h := (sample_error hs ht (d := a*(n+1)^d) (by positivity) (hf n) (r n)).1
    exact div_le_div_of_nonneg_right (neg_le_neg (sub_nonneg.mp h)) (Nat.cast_nonneg n)

end QuantumSpectral
