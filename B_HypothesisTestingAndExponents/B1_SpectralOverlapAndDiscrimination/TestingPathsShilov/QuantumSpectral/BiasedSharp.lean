import QuantumSpectral.Biased

/-! Scalar splits determine the exact pair of constants in all dimensions. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

theorem biased_necessary (a b : ℝ)
    (bound : ∀ X Y : Mat (Fin 1), X + Y = 1 →
      ∃ T : Mat (Fin 1), Eff T ∧ 1-T ≤ a • (X*Xᴴ) ∧ T ≤ b • (Yᴴ*Y)) :
    1 < a ∧ 1 < b ∧ a+b ≤ a*b := by
  have scalar (x y : ℝ) (h : x+y = 1) : 1 ≤ a*x^2 + b*y^2 := by
    obtain ⟨T, _, l, r⟩ := bound (x • 1) (y • 1) (by rw [← add_smul, h, one_smul])
    have e := trace_mono (A := (1 : Mat (Fin 1))) PosSemidef.one (add_le_add l r)
    simp only [sub_add_cancel, Matrix.one_mul, conjTranspose_smul, star_trivial,
      conjTranspose_one, Matrix.mul_smul, trace_add, trace_smul,
      trace_one, Fintype.card_fin, Nat.cast_one, Complex.add_re, Complex.smul_re,
      smul_eq_mul, Complex.one_re, mul_one] at e
    simpa only [pow_two] using e
  have ha : 1 ≤ a := by simpa using scalar 1 0 (by norm_num)
  have hb : 1 ≤ b := by simpa using scalar 0 1 (by norm_num)
  have hab : 0 < a+b := by linarith
  have opt := scalar (b/(a+b)) (a/(a+b)) (by field_simp; ring)
  have eq : a*(b/(a+b))^2 + b*(a/(a+b))^2 = a*b/(a+b) := by
    field_simp
    ring
  rw [eq, le_div_iff₀ hab, one_mul] at opt
  refine ⟨ha.lt_of_ne ?_, hb.lt_of_ne ?_, opt⟩
  · intro e
    rw [← e, one_mul] at opt
    linarith
  · intro e
    rw [← e, mul_one] at opt
    linarith

theorem biased_iff (a b : ℝ) :
    (∀ (m : ℕ) (X Y : Mat (Fin m)), X + Y = 1 →
      ∃ T : Mat (Fin m), Eff T ∧ 1-T ≤ a • (X*Xᴴ) ∧ T ≤ b • (Yᴴ*Y)) ↔
    1 < a ∧ 1 < b ∧ a+b ≤ a*b := by
  refine ⟨fun h => biased_necessary a b (h 1), ?_⟩
  rintro ⟨ha, _, hab⟩ m X Y h
  have p := sub_pos.mpr ha
  obtain ⟨T, ht, l, r⟩ := biased_order (a-1) p X Y h
  rw [show 1 + (a-1) = a by ring] at l
  have le : 1 + 1/(a-1) ≤ b := by
    rw [← le_sub_iff_add_le', div_le_iff₀ p]
    nlinarith only [hab]
  refine ⟨T, ht, l, r.trans ?_⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact (posSemidef_conjTranspose_mul_self Y).smul (sub_nonneg.mpr le)

end QuantumSpectral
