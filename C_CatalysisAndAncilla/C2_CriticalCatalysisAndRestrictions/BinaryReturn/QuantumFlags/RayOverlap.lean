import QuantumFlags.PureFlags

/-! Trace overlap for weighted pure components. Only cross-label
orthogonality and nonnegative weights are needed to identify a witness. -/

namespace QuantumFlags
open Matrix
variable {J H : Type*} [Fintype J] [Fintype H]

private theorem ray_pair_trace (x y : H → ℂ) :
    (vecMulVec x (star x) * vecMulVec y (star y)).trace =
      ((‖rayInner x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, rayInner, map_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def, map_mul, Complex.conj_conj]
  ring

theorem ray_trace_sum (a b : J → ℝ) (x y : J → H → ℂ) :
    (rayState a x * rayState b y).trace =
      ((∑ j, ∑ k, a j * b k * ‖rayInner (x j) (y k)‖ ^ 2 : ℝ) : ℂ) := by
  unfold rayState
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    ray_pair_trace, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem ray_overlap_iff (a b : J → ℝ) (x y : J → H → ℂ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (mixed : ∀ j k, 0 < a j → 0 < b k → j ≠ k → rayInner (x j) (y k) = 0) :
    (rayState a x * rayState b y).trace ≠ 0 ↔
      ∃ j, 0 < a j ∧ 0 < b j ∧ rayInner (x j) (y j) ≠ 0 := by
  rw [ray_trace_sum, Ne, Complex.ofReal_eq_zero]
  constructor
  · intro hn
    by_contra he
    apply hn
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rcases (ha j).eq_or_lt with hj | hj
    · simp [← hj]
    rcases (hb k).eq_or_lt with hk | hk
    · simp [← hk]
    by_cases h : j = k
    · subst k
      have hz : rayInner (x j) (y j) = 0 := by
        by_contra hne
        exact he ⟨j,hj,hk,hne⟩
      simp [hz]
    · simp [mixed j k hj hk h]
  · rintro ⟨j,hj,hk,hne⟩ hz
    have nn (l k) : 0 ≤ a l * b k * ‖rayInner (x l) (y k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (ha l) (hb k)) (sq_nonneg _)
    have row := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => Finset.sum_nonneg fun k _ => nn l k)).mp hz j (Finset.mem_univ j)
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn j k)).mp row j
      (Finset.mem_univ j)
    exact (mul_pos (mul_pos hj hk) (sq_pos_of_pos (norm_pos_iff.mpr hne))).ne' z

theorem pure_flags_iff_trace [DecidableEq J] (a b : J → ℝ) (x y : J → H → ℂ) :
    PureFlags a b x y ↔
      (∀ j, 0 ≤ a j) ∧ (∀ j, 0 ≤ b j) ∧ (∑ j, a j = 1) ∧ (∑ j, b j = 1) ∧
      (∀ j k, 0 < a j → 0 < a k → rayInner (x j) (x k) = if j = k then 1 else 0) ∧
      (∀ j k, 0 < b j → 0 < b k → rayInner (y j) (y k) = if j = k then 1 else 0) ∧
      (∀ j k, 0 < a j → 0 < b k → j ≠ k → rayInner (x j) (y k) = 0) ∧
      (rayState a x * rayState b y).trace ≠ 0 := by
  constructor
  · intro f
    exact ⟨f.nonnegL, f.nonnegR, f.massL, f.massR, f.left, f.right, f.mixed,
      (ray_overlap_iff a b x y f.nonnegL f.nonnegR f.mixed).mpr f.common⟩
  · rintro ⟨ha,hb,ma,mb,l,r,m,t⟩
    exact ⟨ha,hb,ma,mb,l,r,m,(ray_overlap_iff a b x y ha hb m).mp t⟩

end QuantumFlags
