import QuantumSpectral.ShearData

/-! At minimal support the truncated circle moments determine the weights and grid. -/
noncomputable section
namespace QuantumSpectral
open Matrix

variable {n : ℕ} (p : Fin (n+1) → Circle) (w : Fin (n+1) → ℝ)

private def waves : Space (n+1) := Matrix.of fun i a => (p i : ℂ)^a.val
private def dualWaves : Space (n+1) := Matrix.of fun a i => w i • star ((p i : ℂ)^a.val)

private theorem conj_cancel (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [RCLike.star_def, Complex.conj_mul']
  simp

private theorem wave_pair (a b : Fin (n+1)) (ha : a.val ≤ b.val) :
    (dualWaves p w * waves p) a b = ∑ i, w i • ((p i : ℂ)^(b.val - a.val)) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (w i • star ((p i : ℂ)^a.val)) * (p i : ℂ)^b.val = _
  have ex : (p i : ℂ)^b.val = (p i : ℂ)^a.val * (p i : ℂ)^(b.val-a.val) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [smul_mul_assoc, ex, ← mul_assoc, star_pow, ← mul_pow, conj_cancel, one_pow, one_mul]

private theorem wave_flip (a b : Fin (n+1)) :
    (dualWaves p w * waves p) a b = star ((dualWaves p w * waves p) b a) := by
  simp only [Matrix.mul_apply, waves, dualWaves, Matrix.of_apply,
    star_sum, star_mul, star_smul, star_star, star_trivial, smul_mul_assoc]

private theorem waves_moments :
    dualWaves p w * waves p = 1 ↔
      ∀ k : ℕ, k ≤ n → ∑ i, w i • ((p i : ℂ)^k) = (0 : ℂ)^k := by
  constructor
  · intro h k hk
    let b : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have e := wave_pair p w 0 b (Nat.zero_le _)
    rw [h, Matrix.one_apply, Fin.val_zero, Nat.sub_zero] at e
    have z : (0 : Fin (n+1)) = b ↔ k = 0 := by simp [Fin.ext_iff,b,eq_comm]
    by_cases hz : k = 0
    · rw [ite_eq_left (z.mpr hz)] at e
      simpa [b, hz] using e.symm
    · rw [ite_eq_right (mt z.mp hz)] at e
      rw [zero_pow hz]
      exact e.symm
  · intro h
    have upper (a b : Fin (n+1)) (hle : a.val ≤ b.val) :
        (dualWaves p w * waves p) a b = (1 : Space (n+1)) a b := by
      rw [wave_pair p w _ _ hle, h _ (by omega), Matrix.one_apply]
      by_cases eq : a = b
      · simp [eq]
      · have ne : b.val - a.val ≠ 0 := by omega
        rw [ite_eq_right eq, zero_pow ne]
    ext a b
    rcases le_total a.val b.val with hle|hle
    · exact upper a b hle
    · rw [wave_flip, upper b a hle]
      simp [Matrix.one_apply, eq_comm]

private theorem grid_pair (i j : Fin (n+1)) :
    (waves p * dualWaves p w) i j =
      w j • (∑ a ∈ Finset.range (n+1), ((p i : ℂ)/(p j : ℂ))^a) := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have inv : star (p j : ℂ) = (p j : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left (conj_cancel _)
  simp only [waves, dualWaves, Matrix.of_apply, mul_smul_comm, star_pow, inv,
    div_eq_mul_inv, mul_pow]

private theorem grid_diag (i : Fin (n+1)) :
    (waves p * dualWaves p w) i i = 1 ↔ w i = ((↑(n+1) : ℝ))⁻¹ := by
  have h : (p i : ℂ) ≠ 0 := by simp
  rw [grid_pair, div_self h]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← one_div, eq_div_iff (by positivity)]
  apply Iff.intro
  · intro e
    simpa [Complex.smul_re, mul_add] using congrArg Complex.re e
  · intro e
    apply Complex.ext
    · simpa [Complex.smul_re, mul_add] using e
    · simp

private theorem grid_off (i j : Fin (n+1)) (hw : w j ≠ 0) :
    (waves p * dualWaves p w) i j = 0 ↔
      (p i : ℂ)/(p j : ℂ) ≠ 1 ∧ ((p i : ℂ)/(p j : ℂ))^(n+1) = 1 := by
  rw [grid_pair, smul_eq_zero, or_iff_right hw]
  have e := mul_geom_sum ((p i : ℂ)/(p j : ℂ)) (n+1)
  constructor
  · intro h
    refine ⟨fun hz => ?_, ?_⟩
    · rw [hz] at h
      have nonzero : ((↑(n+1) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact nonzero (by simpa only [one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] using h)
    · rw [h, mul_zero] at e
      exact sub_eq_zero.mp e.symm
  · rintro ⟨ne,pow⟩
    rw [pow, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)

theorem phase_rigid :
    (∀ k : ℕ, k ≤ n → ∑ i, w i • ((p i : ℂ)^k) = (0:ℂ)^k) ↔
    (∀ i, w i = ((↑(n+1) : ℝ))⁻¹) ∧
      ∀ i j, i ≠ j → (p i : ℂ)/(p j : ℂ) ≠ 1 ∧ ((p i : ℂ)/(p j : ℂ))^(n+1) = 1 := by
  rw [← waves_moments, mul_eq_one_comm]
  constructor
  · intro e
    have wgt (i : Fin (n+1)) : w i = ((↑(n+1) : ℝ))⁻¹ :=
      (grid_diag p w i).mp (by rw [e, one_apply_eq])
    refine ⟨wgt, fun i j ne => ?_⟩
    exact (grid_off p w i j (by rw [wgt]; positivity)).mp (by rw [e, one_apply_ne ne])
  · rintro ⟨wgt, unit⟩
    ext i j
    by_cases ne : i = j
    · subst j
      rw [one_apply_eq, grid_diag]
      exact wgt i
    · rw [one_apply_ne ne]
      exact (grid_off p w i j (by rw [wgt]; positivity)).mpr (unit i j ne)

end QuantumSpectral
