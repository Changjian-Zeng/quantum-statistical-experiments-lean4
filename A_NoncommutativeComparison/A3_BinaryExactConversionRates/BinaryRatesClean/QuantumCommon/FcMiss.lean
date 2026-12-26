import QuantumCommon.FcPowerCost

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

theorem fcProj_block (A : Sq I) (B : Sq G) :
    binFlagProj (blk A B) = blk (binFlagProj A) (binFlagProj B) := by
  apply binFlagProj_unique
  · unfold IsHermitian
    simp only [blk,fromBlocks_conjTranspose,conjTranspose_zero,
      (binFlagProj_effect A).1.1.eq,(binFlagProj_effect B).1.1.eq]
  · simp [blk,fromBlocks_multiply,binFlagProj_fix]
  · obtain ⟨R,hR⟩ := binFlagProj_factor A
    obtain ⟨S,hS⟩ := binFlagProj_factor B
    exact ⟨blk R S,by simp [blk,fromBlocks_multiply,hR,hS]⟩

theorem fcProj_scale (A : Sq I) {c : ℂ} (hc : c ≠ 0) :
    binFlagProj (c • A) = binFlagProj A := by
  apply binFlagProj_unique (binFlagProj_effect A).1.1
  · rw [Matrix.mul_smul,binFlagProj_fix]
  · obtain ⟨R,hR⟩ := binFlagProj_factor A
    exact ⟨c⁻¹ • R,by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hc,hR]⟩

theorem fcProj_zero (i : Fin 2) (c : ℂ) :
    binFlagProj (c • (Matrix.single i i 1 : Sq (Fin 2))) =
      if c = 0 then 0 else Matrix.single i i 1 := by
  split
  next he =>
    rw [he,zero_smul]
    exact binFlagProj_unique (by simp [IsHermitian]) (by simp) ⟨0,by simp⟩
  next he =>
    rw [fcProj_scale _ he]
    exact binFlagProj_unique (by simp [IsHermitian])
      (by rw [single_mul_single_same,one_mul]) ⟨1,by simp⟩

theorem fcMiss (X : Fin 2 → Sq I) {i j : Fin 2} (h : j ≠ i) (hp : 0 < p j) :
    binMiss (fcRows X p i) (fcRows X p j) = p i * binMiss (X i) (X j) := by
  have ha : (p j : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq (c d : ℂ) : binFlagProj (c • (Matrix.single j j 1 : Sq (Fin 2))) *
      (d • Matrix.single i i 1) = 0 := by
    rw [fcProj_zero, Matrix.mul_smul]
    split
    · simp
    · rw [single_mul_single_of_ne _ _ _ _ h,smul_zero]
  have ht (A : Sq I) : (blk A (0 : Sq (Fin 2))).trace = A.trace := by
    simp [blk, Matrix.trace,Fintype.sum_sum_type]
  unfold binMiss
  have hf (k) : fcRows X p k = blk ((p k : ℂ) • X k) (((1-p k:ℝ):ℂ) • (Matrix.single k k 1 : Sq (Fin 2))) := rfl
  rw [hf i,hf j]
  rw [fcProj_block,fcProj_scale _ ha]
  simp only [blk, fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    hq,Matrix.mul_smul,smul_zero]
  rw [show ∀ A : Sq I, (fromBlocks A 0 0 (0 : Sq (Fin 2))).trace = A.trace from ht]
  simp [trace_smul]

theorem fcFailure (X : Fin 2 → Sq I) (hp : 0 < p 1) :
    binFailure (fcRows X p) = p 0 * binFailure X := fcMiss X one_ne_zero hp

end QuantumCommon
