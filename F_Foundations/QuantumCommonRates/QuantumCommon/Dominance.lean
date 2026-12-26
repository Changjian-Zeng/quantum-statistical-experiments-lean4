import QuantumErasure.Stochastic

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

/-- The inequalities are the exact condition for a probability vector
    completing q as a mixture of p and a residual distribution. -/
private theorem residual_distribution {ο : Type} [Fintype ο]
    (p q : ο → ℝ) (s : ℝ) (hq : ∀ j, 0 ≤ q j)
    (sp : ∑ j, p j = 1) (sq : ∑ j, q j = 1)
    (hs' : s ≤ 1) (h : ∀ j, s * p j ≤ q j) :
    ∃ w : ο → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      ∀ j, s * p j + w j * (1 - s) = q j := by
  have hsum : ∑ j, (q j - s * p j) = 1 - s := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sp, sq, mul_one]
  rcases hs'.eq_or_lt with he | hlt
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (h j))).mp
        (hsum.trans (sub_eq_zero.mpr he.symm))
    refine ⟨q, hq, sq, fun j => ?_⟩
    rw [sub_eq_zero.mpr he.symm, mul_zero, add_zero]
    exact (sub_eq_zero.mp (hz j (Finset.mem_univ _))).symm
  · have hd := sub_pos.mpr hlt
    refine ⟨fun j => (q j - s * p j) / (1 - s),
      fun j => div_nonneg (sub_nonneg.mpr (h j)) hd.le, ?_, fun j => ?_⟩
    · rw [← Finset.sum_div, hsum, div_self hd.ne']
    · rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- On the support of x, the likelihood of z is constant. A common quantum
    channel exists exactly under coordinatewise domination of the outputs.
    The sufficient direction uses only a classical stochastic channel. -/
theorem dominated_iff {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    (x z : ι → ℝ) (p q : ο → ℝ) (s : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (sx : ∑ i, x i = 1) (sz : ∑ i, z i = 1) (sp : ∑ j, p j = 1) (sq : ∑ j, q j = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : ∀ i, x i ≠ 0 → z i = s * x i) :
    (∃ Φ : CPTPMap ι ο,
      Φ.apply (diagonal (fun i => (x i : ℂ))) = diagonal (fun j => (p j : ℂ)) ∧
      Φ.apply (diagonal (fun i => (z i : ℂ))) = diagonal (fun j => (q j : ℂ))) ↔
    ∀ j, s * p j ≤ q j := by
  constructor
  · rintro ⟨Φ, h0, h1⟩
    have hd : (diagonal (fun i => (z i : ℂ)) -
        (s : ℂ) • diagonal (fun i => (x i : ℂ))).PosSemidef := by
      rw [← diagonal_smul, diagonal_sub, Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Pi.smul_apply, smul_eq_mul, sub_nonneg]
      have hi : s * x i ≤ z i := by
        by_cases hi : 0 < x i
        · exact (h i hi.ne').symm.le
        · exact (mul_nonpos_of_nonneg_of_nonpos hs (not_lt.mp hi)).trans (hz i)
      exact_mod_cast hi
    have ht := Φ.apply_posSemidef hd
    rw [Φ.apply_sub, Φ.apply_smul, h0, h1, ← diagonal_smul, diagonal_sub,
      Matrix.posSemidef_diagonal_iff] at ht
    intro j
    have hj := ht j
    rw [Pi.smul_apply, smul_eq_mul, sub_nonneg] at hj
    exact_mod_cast hj
  · intro hdom
    obtain ⟨w, hw, sw, hwq⟩ := residual_distribution p q s hq sp sq hs' hdom
    let K := fun j i => if 0 < x i then p j else w j
    have hn : ∀ j i, 0 ≤ K j i := by
      intro j i
      dsimp [K]
      split
      · exact hp j
      · exact hw j
    have hsum : ∀ i, ∑ j, K j i = 1 := by
      intro i
      by_cases hi : 0 < x i <;> simp [K, hi, sp, sw]
    have kx (j) : ∑ i, K j i * x i = p j := by
      calc
        _ = ∑ i, p j * x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases (hx i).eq_or_lt with hi | hi
          · simp [← hi]
          · simp [K, hi]
        _ = _ := by rw [← Finset.mul_sum, sx, mul_one]
    have kz (j) : ∑ i, K j i * z i = q j := by
      calc
        _ = ∑ i, (s * (K j i * x i) + w j * (z i - s * x i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases (hx i).eq_or_lt with hi | hi
          · simp [K, ← hi]
          · rw [h i hi.ne', sub_self, mul_zero, add_zero, mul_left_comm]
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, kx, ← Finset.mul_sum,
            Finset.sum_sub_distrib, ← Finset.mul_sum, sz, sx, mul_one, hwq]
    obtain ⟨Φ, hΦ⟩ := QuantumErasure.stochastic_channel K hn hsum
    exact ⟨Φ, by simp only [hΦ, kx], by simp only [hΦ, kz]⟩

end QuantumCommon
