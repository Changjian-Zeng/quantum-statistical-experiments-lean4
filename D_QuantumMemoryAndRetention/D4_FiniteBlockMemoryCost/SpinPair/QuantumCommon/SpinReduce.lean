import QuantumCommon.SpinChoi
import QuantumCommon.SpinShorten

namespace QuantumCommon

open Matrix

private theorem spin_choi_scale {G H : Type} (A : Matrix H G ℂ) {a : ℝ} (ha : 0 ≤ a) :
    spinChoi ((Real.sqrt a : ℂ) • A) = a • spinChoi A := by
  funext i
  have hs : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha]
  simp only [spinChoi, Matrix.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Pi.smul_apply, Complex.real_smul]
  rw [← hs]
  ring

private theorem spin_scale_rank {G H : Type} [Fintype G] (a : ℂ) (A : Matrix H G ℂ) :
    (a • A).rank ≤ A.rank := by
  classical
  have ht : a • A = A * (a • (1 : Matrix G G ℂ)) := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [ht]
  exact Matrix.rank_mul_le_left _ _

theorem spin_reduce {G H : Type} [Fintype G] [Fintype H] {r R k : ℕ}
    (L : Fin r → Matrix H G ℂ) (hr : ∀ j, (L j).rank ≤ k)
    (h : 2 * (Fintype.card G)^2 * (Fintype.card H)^2 < R) :
    ∃ M : Fin R → Matrix H G ℂ, (∀ j, (M j).rank ≤ k) ∧
      (∑ j, (M j)ᴴ * M j) = ∑ j, (L j)ᴴ * L j ∧
      ∀ X : Matrix G G ℂ, (∑ j, M j * X * (M j)ᴴ) = ∑ j, L j * X * (L j)ᴴ := by
  have he : Module.finrank ℝ ((G × H × G × H) → ℂ) < R := by
    refine lt_of_eq_of_lt ?_ h
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, smul_eq_mul]
    ring
  obtain ⟨w,f,hw,hf⟩ := spin_shorten (fun j => spinChoi (L j)) he
  let M (j : Fin R) : Matrix H G ℂ := (Real.sqrt (w j) : ℂ) • ((f j).elim 0 L)
  refine ⟨M, fun j => (spin_scale_rank _ _).trans ?_, spin_choi M L ?_⟩
  · cases f j with
    | none => simp
    | some i => exact hr i
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hf
    unfold M
    rw [spin_choi_scale _ (hw j)]
    cases f j with
    | none => simp [spinChoi, funext_iff]
    | some i => rfl

end QuantumCommon
