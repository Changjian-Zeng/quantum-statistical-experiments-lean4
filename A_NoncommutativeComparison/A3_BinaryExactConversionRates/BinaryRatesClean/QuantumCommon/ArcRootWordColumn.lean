import QuantumCommon.ArcRootWordBlocks

/-! Test the Choi form on a linked block column. Its weighted value is
the Hilbert-Schmidt square of an explicit input matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

private theorem arcRoot_units (i j c : I) :
    (Matrix.single i c 1 : Sq I) * Matrix.single c j 1 = Matrix.single i j 1 := by
  ext a b
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite]
  split_ifs <;> rfl

omit [DecidableEq I] in
private theorem arcRoot_cyclic (A B H : Sq I) :
    (Aᴴ * H * B).trace = (B * Aᴴ * H).trace := by
  rw [trace_mul_cycle]

theorem arcRoot_column_test (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (T : Sq I →ₗ[ℂ] Sq J) (Z : I → Sq J) (c : I) :
    let Q := mpow (Y u) (1/2)
    (∀ H A B, ArcRootLink X Y u A B → (B * (Q * T H * Q)).trace = (A * H).trace) →
    (∀ i, ∃ A, ArcRootLink X Y u A (Z i)) →
    0 ≤ ∑ i, ∑ j, ((Z i * Q)ᴴ * T (Matrix.single i j 1) * (Z j * Q)).trace := by
  intro Q ht hz
  let V (i : I) := arcRootShift (Y u) (-1) (Z i)
  have ev (i : I) : Z i * Q = Q * V i := by
    simp only [V,arcRootShift,Int.cast_neg,Int.cast_one,neg_neg,Q,← Matrix.mul_assoc,
      (mean_sqrt_products (hy u).1).2.1,Matrix.one_mul]
  have hv (i : I) : ∃ A, ArcRootLink X Y u A (V i) := by
    obtain ⟨_,ha⟩ := hz i
    exact ⟨_,ha.shift hx hy (-1)⟩
  choose U hu using hv
  let F (i : I) := Matrix.single c i (1:ℂ) * U i
  have he (i j : I) :
      ((Z i * Q)ᴴ * T (Matrix.single i j 1) * (Z j * Q)).trace = ((F i)ᴴ * F j).trace := by
    have hq : Q.IsHermitian := (mpow_posDef (hy u).1 _).1
    rw [ev i,ev j,conjTranspose_mul,hq.eq]
    have h := ht (Matrix.single i j 1) _ _ ((hu j).mul ((hu i).star hx hy))
    calc
      _ = ((V i)ᴴ * (Q * T (Matrix.single i j 1) * Q) * V j).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((U i)ᴴ * Matrix.single i j 1 * U j).trace := by
        rw [arcRoot_cyclic,arcRoot_cyclic (U i),h]
      _ = _ := by
        unfold F
        rw [conjTranspose_mul,conjTranspose_single,star_one,Matrix.mul_assoc,
          Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.single i c 1),arcRoot_units]
  simp_rw [he]
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (∑ i, F i)).trace_nonneg
  rw [conjTranspose_sum,Matrix.sum_mul,trace_sum] at hp
  simpa only [Matrix.mul_sum,trace_sum] using hp

end QuantumCommon
