import QuantumCommon.JdWeight

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I] {A V W : Sq I} {x y K : ℝ}

/-- Weighted triangle inequality for a possibly singular matrix A. -/
theorem jdInitial_add (ha : 0 ≤ A) (hx : 0 < x) (hy : 0 < y)
    (hv : JdWeight A V (x^2)) (hw : JdWeight A W (y^2)) :
    JdWeight A (V+W) ((x+y)^2) := by
  have hg := (ha.posSemidef.mul_mul_conjTranspose_same (y • V - x • W)).nonneg
  have he : (x*y) • ((V+W)*A*(V+W)ᴴ) + (y • V - x • W)*A*(y • V - x • W)ᴴ =
      (y*(x+y)) • (V*A*Vᴴ) + (x*(x+y)) • (W*A*Wᴴ) := by
    simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_smul,star_trivial,
      Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    module
  have hs : (x*y) • ((V+W)*A*(V+W)ᴴ) ≤ (x*y) • ((x+y)^2 • A) := by
    refine le_trans (le_add_of_nonneg_right hg) ?_
    rw [he]
    refine le_trans (add_le_add
      (smul_le_smul_of_nonneg_left hv (show 0 ≤ y*(x+y) by positivity))
      (smul_le_smul_of_nonneg_left hw (show 0 ≤ x*(x+y) by positivity))) ?_
    exact le_of_eq (by module)
  have ht := smul_le_smul_of_nonneg_left hs (show 0 ≤ (x*y)⁻¹ by positivity)
  rw [smul_smul,inv_mul_cancel₀ (mul_pos hx hy).ne',one_smul,
    smul_smul,inv_mul_cancel₀ (mul_pos hx hy).ne',one_smul] at ht
  exact ht

theorem jdInitial_sum {E : Type} (ha : 0 ≤ A) (hK : 0 < K)
    (P : E → Sq I) (hp : ∀ i, JdWeight A (P i) (K^2)) (s : Finset E) :
    JdWeight A (1+∑ i ∈ s, P i) ((1+s.card*K)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [JdWeight]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ,
      add_mul,one_mul,add_comm (P i),← add_assoc,← add_assoc]
    exact jdInitial_add ha (by positivity) hK ih (hp i)

/-- The unnormalized average has a bound independent of the number of slots. -/
theorem jdInitial {k : ℕ} (ha : 0 ≤ A) (hK : 1 ≤ K) (hk : 1 ≤ k)
    (P : Fin k → Sq I) (hp : ∀ i, JdWeight A (P i) (K^2)) :
    JdWeight A ((k:ℝ)⁻¹ • (1+∑ i, P i)) ((K+1)^2) := by
  have hkp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hkp' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := jdInitial_sum ha (zero_lt_one.trans_le hK) P hp Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  unfold JdWeight
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  refine le_trans (smul_le_smul_of_nonneg_left h (by positivity)) ?_
  rw [smul_smul,← sq,← mul_pow]
  apply smul_le_smul_of_nonneg_right _ ha
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [inv_mul_le_iff₀ hkp]
  linarith

end QuantumCommon
