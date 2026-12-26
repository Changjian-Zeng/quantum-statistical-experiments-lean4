import QuantumCommon.ArcRootWordColumn

/-! Choi positivity of the transfer from weighted trace identities. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

omit [DecidableEq I] in
private theorem arcRoot_column_pos (Q : Sq J) (hq : Q.PosDef) (Z : I → Sq J)
    (hn : ∃ i, Z i ≠ 0) :
    0 < (∑ i, ((Z i * Q)ᴴ * (Z i * Q)).trace).re := by
  rw [Complex.re_sum]
  have h (i : I) := Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (Z i * Q)).trace_nonneg
  apply Finset.sum_pos' (fun i _ => (h i).1)
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h i).1 ?_⟩
  intro e
  apply hi
  apply hq.isUnit.mul_right_cancel
  rw [Matrix.zero_mul]
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext e.symm (h i).2.symm)

theorem arcRoot_choi_pos (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (T : Sq I →ₗ[ℂ] Sq J) (hg : ∀ H, ∃ A, ArcRootLink X Y u A (T H))
    (ht : ∀ H A B, ArcRootLink X Y u A B →
      (B * (mpow (Y u) (1/2) * T H * mpow (Y u) (1/2))).trace = (A * H).trace)
    (ha : ∀ H, T Hᴴ = (T H)ᴴ) : (choiOnPairs T).PosSemidef := by
  have hc : (choiOnPairs T).IsHermitian := by
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change (T (Matrix.single j i 1))ᴴ k l = T (Matrix.single i j 1) k l
    rw [← ha,conjTranspose_single,star_one]
  have h (w : I × J) : 0 ≤ hc.eigenvalues w := by
    obtain ⟨Z,hz,hn,he⟩ := arcRoot_choi_column T hg hc w
    let Q := mpow (Y u) (1/2)
    let d := hc.eigenvalues w
    have hp := arcRoot_column_test hx hy T Z w.1 ht hz
    have e (i : I) :
        (∑ j, ((Z i * Q)ᴴ * T (Matrix.single i j 1) * (Z j * Q)).trace) =
          (d:ℂ) * ((Z i * Q)ᴴ * (Z i * Q)).trace := by
      calc
        _ = ((Z i * Q)ᴴ * ((∑ j, T (Matrix.single i j 1) * Z j) * Q)).trace := by
          simp only [Matrix.sum_mul,Matrix.mul_sum,trace_sum,Matrix.mul_assoc]
        _ = _ := by rw [he,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
    change 0 ≤ ∑ i, ∑ j, ((Z i * Q)ᴴ * T (Matrix.single i j 1) * (Z j * Q)).trace at hp
    simp_rw [e] at hp
    rw [← Finset.mul_sum] at hp
    have g := (Complex.nonneg_iff.mp hp).1
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at g
    exact nonneg_of_mul_nonneg_left g (arcRoot_column_pos Q (mpow_posDef (hy u).1 _) Z hn)
  rw [spec_eq hc]
  exact (mean_block_diag_psd h).mul_mul_conjTranspose_same _

end QuantumCommon
