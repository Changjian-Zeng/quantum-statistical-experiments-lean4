import QuantumCommon.SpinGrowth
import QuantumCommon.SpinTensor

/-! Normalized one-step growth and its iteration up to a prescribed corner. -/
namespace QuantumCommon

private theorem scaled_step {D K A B x y r v : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hA : 0 < A) (hB : 0 < B) (he : B*K = A*D)
    (hx : 0 ≤ x) (hr : 0 < r) (hv : v^2*K ≤ r^2*D) (hs : r*D*x ≤ K*y) :
    v^2 * (x^2/A) ≤ y^2/B := by
  have hz := pow_le_pow_left₀ (mul_nonneg (mul_pos hr hD).le hx) hs 2
  have hh : v^2 * D * x^2 ≤ K * y^2 := by
    apply le_of_mul_le_mul_left _ hK
    linarith only [hz, mul_le_mul_of_nonneg_right hv (mul_nonneg hD.le (sq_nonneg x))]
  rw [← mul_div_assoc, div_le_div_iff₀ hA hB]
  apply le_of_mul_le_mul_left _ hK
  linarith only [mul_le_mul_of_nonneg_left hh hA.le,
    congrArg (fun t : ℝ => v^2*x^2*t) he]

variable {c s r v : ℝ} {h i j k : ℕ}

theorem target_entry_step (hi : i < h) (hr : 0 < r)
    (hx : 0 ≤ spinCoeff c s h j i)
    (hv : v^2*((i:ℝ)+1) ≤ r^2*((h:ℝ)-i))
    (hs : r*((h:ℝ)-i)*spinCoeff c s h j i ≤ ((i:ℝ)+1)*spinCoeff c s h j (i+1)) :
    v^2 * spinEntry c s h i j ^ 2 ≤ spinEntry c s h (i+1) j ^ 2 := by
  have hA : 0 < (h.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi.le
  have hB : 0 < (h.choose (i+1) : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hD : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq h i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le] at he
  have ht := scaled_step hD (by positivity : 0 < (i:ℝ)+1) hA hB he hx hr hv hs
  rw [spinEntry, spinEntry, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  convert mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (h.choose j)) using 1 <;> ring

theorem target_growth_sum (f : ℕ → ℝ) (hv : 1 < v)
    (hf : ∀ i < k, v^2 * f i ^ 2 ≤ f (i+1) ^ 2) :
    ∑ i ∈ Finset.range (k+1), f i ^ 2 ≤ v^2/(v^2-1) * f k ^ 2 := by
  have hd : 0 < v^2-1 := by nlinarith
  have hs := Finset.sum_le_sum (s := Finset.range k) fun i hi => hf i (Finset.mem_range.mp hi)
  rw [← Finset.mul_sum] at hs
  have h₁ := Finset.sum_range_succ (fun i => f i ^ 2) k
  have h₂ := Finset.sum_range_succ' (fun i => f i ^ 2) k
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [hs,h₂,sq_nonneg (f 0),congrArg (fun t : ℝ => v^2*t) h₁]

theorem target_growth_column (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hj : j ≤ h) (hk : k ≤ h) (hr : 0 < r) (hw : c*r ≤ s)
    (hb : spinBarrier c s h j k r) (hv : 1 < v)
    (hh : v^2*k ≤ r^2*((h:ℝ)-k)) :
    ∑ i ∈ Finset.range (k+1), spinEntry c s h i j ^ 2 ≤
      v^2/(v^2-1) * spinEntry c s h k j ^ 2 := by
  refine target_growth_sum (fun i => spinEntry c s h i j) hv ?_
  intro i hi
  obtain ⟨hx,he⟩ := spin_constant hc hs hu hj hk hr hw hb i hi.le
  refine target_entry_step (hi.trans_le hk) hr hx.le ?_ (he hi)
  have hi' : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
  exact (mul_le_mul_of_nonneg_left hi' (sq_nonneg v)).trans (hh.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hi.le) _) (sq_nonneg r)))

end QuantumCommon
