import CoupledPaths

noncomputable section
namespace LieMemory
open scoped Matrix.Norms.Frobenius

theorem sample_scale {d u : ℕ} (N : ReadoutData d u) (a : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ A q : ℝ, 0 < A ∧ 0 < q ∧ ∀ n m : ℕ, 0 < m →
      ∃ τ r : ℝ, 0 < τ ∧ 2*τ ≤ δ ∧ 2*τ ≤ 1 ∧ 0 ≤ r ∧
        m * r^2 ≤ A^2 * (((n-m:ℕ):ℝ)+1) ∧ q ≤ τ * (((n-m:ℕ):ℝ)+1) ∧
        2 * (16 * (|a| + 1) + |Real.log (2 * (u:ℝ))|) * (((n-m:ℕ):ℝ)+1) *
          (decodeSize N.F + 1)^2 ≤ m * r^2 ∧
        16 * kernelSize * τ * (((n-m:ℕ):ℝ)*a) ≤ 1 := by
  let B := 2 * (16 * (|a| + 1) + |Real.log (2 * (u:ℝ))|) * (decodeSize N.F + 1)^2
  let D := 16 * kernelSize * (|a| + 1)
  let q := min (min (δ/2) (1/2)) (1/D)
  have hk := kernelSize_positive
  have hB : 0 < B + 1 := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hq : 0 < q := by unfold q; positivity
  refine ⟨Real.sqrt (B+1),q,Real.sqrt_pos.mpr hB,hq,fun n m hm => ?_⟩
  let y := ((n-m:ℕ):ℝ)
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hp : 0 < y + 1 := by positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let τ := q / (y + 1)
  let r := Real.sqrt ((B+1) * (y+1) / m)
  have ht : 0 < τ := div_pos hq hp
  have eq : τ * (y+1) = q := div_mul_cancel₀ _ hp.ne'
  have tq : τ ≤ q := by
    rw [← eq]
    exact le_mul_of_one_le_right ht.le (by linarith)
  have td : τ ≤ δ/2 := tq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have tu : τ ≤ 1/2 := tq.trans ((min_le_left _ _).trans (min_le_right _ _))
  have scale : (m:ℝ) * r^2 = (B+1) * (y+1) := by
    rw [mul_comm,Real.sq_sqrt (by positivity : 0 ≤ (B+1) * (y+1) / m),
      div_mul_cancel₀ _ hm'.ne']
  refine ⟨τ,r,ht,by linarith,by linarith,Real.sqrt_nonneg _,?_,eq.ge,?_,?_⟩
  · rw [scale,Real.sq_sqrt hB.le]
  · rw [scale]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one :
      B ≤ B+1) hp.le)
    unfold B y
    exact le_of_eq (by ring)
  · have hqD : q * D ≤ 1 := (le_div_iff₀ hD).mp (min_le_right _ _)
    have bound : y*a ≤ (y+1)*(|a|+1) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one))
        hy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    calc
      _ ≤ 16 * kernelSize * τ * ((y+1)*(|a|+1)) :=
        mul_le_mul_of_nonneg_left bound (by positivity)
      _ = τ * (y+1) * D := by unfold D; ring
      _ ≤ 1 := by rw [eq]; exact hqD

end LieMemory
