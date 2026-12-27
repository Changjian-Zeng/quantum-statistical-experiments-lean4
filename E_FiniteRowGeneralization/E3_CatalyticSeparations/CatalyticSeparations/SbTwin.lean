import SepNegative

namespace CatSep
open QCert Matrix
open scoped MatrixOrder ComplexOrder

variable {k : ℕ}

private theorem inj_by_mass {I : Type} {A : Fin 3 → Sq I} (a : I)
    {r : ℝ} (hr : 0 < r) (h : ∀ i : Fin 3, (A i a a).re = (i.val : ℝ) * r) :
    Function.Injective A := by
  intro i j hij
  have e := congrArg (fun M : Sq I => (M a a).re) hij
  rw [h, h] at e
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ hr.ne' e

theorem src_injective (hk : 2 ≤ k) : Function.Injective (src k) := by
  apply inj_by_mass 2 (w_pos hk)
  intro i
  fin_cases i <;> norm_num [src]

private theorem dst_mass (k : ℕ) (b : Bool) (i : Fin 3) :
    dst k b i 1 1 = (↑((i.val : ℝ) * (t k/2)) : ℂ) := by
  fin_cases i <;> cases b <;> norm_num [dst, mix, center, side] <;> ring

theorem dst_injective (hk : 2 ≤ k) (b : Bool) : Function.Injective (dst k b) := by
  apply inj_by_mass 1 (half_pos (t_pos hk))
  intro i
  rw [dst_mass, Complex.ofReal_re]

private def flipSign : Sq (Fin 2) := !![1,0;0,-1]

private theorem flip_unitary : flipSignᴴ * flipSign = 1 ∧ flipSign * flipSignᴴ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [flipSign, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem flip_mix (u : ℝ) : flipSign * mix false u * flipSignᴴ = mix true u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipSign, mix, center, side, Matrix.mul_apply, Fin.sum_univ_two]

theorem twin_unitary (k : ℕ) (i : Fin 3) :
    ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * dst k false i * Uᴴ = dst k true i := by
  fin_cases i
  · exact ⟨1, by simp, by simp, by simp [dst]⟩
  · exact ⟨1, by simp, by simp, by simp [dst]⟩
  · exact ⟨flipSign, flip_unitary.1, flip_unitary.2, flip_mix _⟩

theorem twin_charpoly (k : ℕ) (i : Fin 3) :
    (dst k false i).charpoly = (dst k true i).charpoly := by
  obtain ⟨U, hu, _, e⟩ := twin_unitary k i
  rw [← e, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

theorem twin_range (hk : 2 ≤ k) (i : Fin 3) :
    LinearMap.range (dst k false i).mulVecLin = LinearMap.range (dst k true i).mulVecLin := by
  have full (b : Bool) : LinearMap.range (mix b (2 * t k)).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr
      (mix_pd b (by linarith [t_pos hk]) (t_small hk)).isUnit)
  fin_cases i <;> simp [dst, full]

private theorem cap_mass (A : Sq (Fin 2)) : Q * A * Q = A 1 1 • Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]

theorem twin_cap (k : ℕ) (i : Fin 3) : Q * dst k false i * Q = Q * dst k true i * Q := by
  rw [cap_mass, cap_mass, dst_mass, dst_mass]

end CatSep
