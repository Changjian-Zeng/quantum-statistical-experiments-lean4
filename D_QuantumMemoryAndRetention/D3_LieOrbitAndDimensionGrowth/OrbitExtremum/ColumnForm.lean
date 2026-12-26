import PositiveSlice

noncomputable section
namespace JointTransport
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem units_entry (i j c : I) :
    (Matrix.single i c 1 : Sq I) * Matrix.single c j 1 = Matrix.single i j 1 := by
  ext a b
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite]
  split_ifs <;> rfl

omit [DecidableEq I] in
theorem cyclic (A B H : Sq I) : (Aᴴ * H * B).trace = (B * Aᴴ * H).trace := by
  rw [trace_mul_cycle]

variable {E : Type} [Ring E] [StarRing E] [Algebra ℂ E]
    (f : E →⋆ₐ[ℂ] Sq I) (g : E →⋆ₐ[ℂ] Sq J)

theorem test_column (Q : Sq J) (T : Sq I →ₗ[ℂ] Sq J)
    (hq : Q.IsHermitian) (central : ∀ a, Commute Q (g a))
    (pair : ∀ H b, (g b * (Q * T H * Q)).trace = (f b * H).trace)
    (Z : I → E) (c : I) :
    0 ≤ ∑ i, ∑ j, ((g (Z i) * Q)ᴴ * T (Matrix.single i j 1) * (g (Z j) * Q)).trace := by
  let F (i : I) := Matrix.single c i (1 : ℂ) * f (Z i)
  have he (i j : I) :
      ((g (Z i) * Q)ᴴ * T (Matrix.single i j 1) * (g (Z j) * Q)).trace =
      ((F i)ᴴ * F j).trace := by
    rw [← (central _).eq, ← (central _).eq, conjTranspose_mul, hq.eq]
    have h := pair (Matrix.single i j 1) (Z j * star (Z i))
    simp only [map_mul, map_star, star_eq_conjTranspose] at h
    calc
      _ = ((g (Z i))ᴴ * (Q * T (Matrix.single i j 1) * Q) * g (Z j)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((f (Z i))ᴴ * Matrix.single i j 1 * f (Z j)).trace := by
        rw [cyclic, cyclic (f (Z i)), h]
      _ = _ := by
        unfold F
        rw [conjTranspose_mul, conjTranspose_single, star_one, Matrix.mul_assoc,
          Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single i c 1), units_entry]
  simp_rw [he]
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (∑ i, F i)).trace_nonneg
  rw [conjTranspose_sum, Matrix.sum_mul, trace_sum] at hp
  simpa only [Matrix.mul_sum, trace_sum] using hp

omit [DecidableEq I] in
theorem column_pos (Q : Sq J) (unit : IsUnit Q) (Z : I → Sq J)
    (hn : ∃ i, Z i ≠ 0) :
    0 < (∑ i, ((Z i * Q)ᴴ * (Z i * Q)).trace).re := by
  rw [Complex.re_sum]
  have h (i : I) := Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (Z i * Q)).trace_nonneg
  apply Finset.sum_pos' (fun i _ => (h i).1)
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i).1 ?_⟩
  intro e
  apply hi
  apply unit.mul_right_cancel
  rw [Matrix.zero_mul]
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext e.symm (h i).2.symm)

theorem choi_pos (Q : Sq J) (T : Sq I →ₗ[ℂ] Sq J)
    (hq : Q.IsHermitian) (unit : IsUnit Q) (central : ∀ a, Commute Q (g a))
    (pair : ∀ H b, (g b * (Q * T H * Q)).trace = (f b * H).trace)
    (rangeT : ∀ H, ∃ a, g a = T H) (adj : ∀ H, T Hᴴ = (T H)ᴴ) :
    (choi T).PosSemidef := by
  have hc : (choi T).IsHermitian := by
    apply Matrix.ext
    rintro ⟨i, k⟩ ⟨j, l⟩
    change (T (Matrix.single j i 1))ᴴ k l = T (Matrix.single i j 1) k l
    rw [← adj, conjTranspose_single, star_one]
  apply hc.posSemidef_iff_eigenvalues_nonneg.mpr
  intro w
  obtain ⟨Z, hn, he⟩ := eigen_column g T rangeT hc w
  let d := hc.eigenvalues w
  have hp := test_column f g Q T hq central pair Z w.1
  have e (i : I) :
      (∑ j, ((g (Z i) * Q)ᴴ * T (Matrix.single i j 1) * (g (Z j) * Q)).trace) =
        (d : ℂ) * ((g (Z i) * Q)ᴴ * (g (Z i) * Q)).trace := by
    calc
      _ = ((g (Z i) * Q)ᴴ * ((∑ j, T (Matrix.single i j 1) * g (Z j)) * Q)).trace := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.mul_assoc]
      _ = _ := by rw [he, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  simp_rw [e] at hp
  rw [← Finset.mul_sum] at hp
  have z := (Complex.nonneg_iff.mp hp).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at z
  exact nonneg_of_mul_nonneg_left z (column_pos Q unit (fun i => g (Z i)) hn)

omit [DecidableEq J] in
theorem choi_conjugate (T F : Sq I →ₗ[ℂ] Sq J) (Q : Sq J)
    (hf : ∀ H, F H = Q * T H * Qᴴ) (hp : (choi T).PosSemidef) :
    (choi F).PosSemidef := by
  let L := (1 : Sq I) ⊗ₖ Q
  have e : choi F = L * choi T * Lᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [choi, hf, L, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      ite_mul, apply_ite]
  rw [e]
  exact hp.mul_mul_conjTranspose_same _

end JointTransport