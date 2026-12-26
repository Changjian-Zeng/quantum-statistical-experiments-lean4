import SpectralMaximum

noncomputable section
namespace ListSpectrum
open scoped ENNReal
variable {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]

def slopes (u y : M) : Set ℝ :=
  {r | ∃ n m : ℕ, 0 < n ∧ m • y ≤ n • u ∧ r = (m:ℝ)/n}

def capacity (u y : M) : ℝ≥0∞ := sSup (ENNReal.ofReal '' slopes u y)

omit [AddLeftMono M] in
theorem slope_le {u y : M} {n m : ℕ} (hn : 0 < n) (he : m • y ≤ n • u) :
    ENNReal.ofReal ((m:ℝ)/n) ≤ capacity u y :=
  le_sSup (Set.mem_image_of_mem ENNReal.ofReal (show (m:ℝ)/n ∈ slopes u y from
    ⟨n,m,hn,he,rfl⟩))

variable (h0 : ∀ x : M, 0 ≤ x) {u : M}
include h0

theorem zero_top {y : M} (hy : y ≤ 0) : capacity u y = ∞ := by
  by_contra h
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
  apply hn.not_ge
  have e := slope_le Nat.zero_lt_one ((nsmul_le_nsmul_right hy n).trans
    (show n • (0:M) ≤ (1:ℕ) • u by rw [smul_zero,one_smul]; exact h0 u))
  simpa using e

theorem positive_inverse (hu : Universal u) (y : M) : 0 < capacity u y := by
  obtain ⟨n,hn⟩ := hu y
  have h : (1:ℕ) • y ≤ (n+1) • u := by
    rw [one_smul,succ_nsmul]
    exact hn.trans (le_add_of_nonneg_right (h0 u))
  exact lt_of_lt_of_le (by rw [ENNReal.ofReal_pos]; positivity)
    (slope_le (Nat.succ_pos n) h)

theorem capacity_inverse (hu : Universal u) (y : M) :
    capacity u y = (envelope u y)⁻¹ := by
  rw [maximum h0 hu]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨_,⟨n,m,hn,he,rfl⟩,rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp
    rw [ENNReal.le_inv_iff_mul_le,← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (height_le hm he)
  by_cases h : capacity u y = ∞
  · simp [h]
  rw [ENNReal.inv_le_iff_inv_le,
    ← ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr (positive_inverse h0 hu y).ne')
      ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (height_pos hu y)]
  refine le_csInf (scale_nonempty hu y) ?_
  rintro _ ⟨n,m,hn,he,rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [zero_smul] at he
    have e : y ≤ n • y := by
      simpa using nsmul_le_nsmul_left (h0 y) (show 1 ≤ n from hn)
    exact (h (zero_top h0 (e.trans he))).elim
  have e := ENNReal.inv_le_inv.mpr (slope_le hm he)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.inv_div
    (.inl ENNReal.ofReal_ne_top) (.inl (by simp [hm.ne'])),
    ← ENNReal.ofReal_div_of_pos (by positivity)] at e
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ (m:ℝ)/n by positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top e

end ListSpectrum

#print axioms ListSpectrum.slopes
#print axioms ListSpectrum.capacity
#print axioms ListSpectrum.slope_le
#print axioms ListSpectrum.zero_top
#print axioms ListSpectrum.positive_inverse
#print axioms ListSpectrum.capacity_inverse
