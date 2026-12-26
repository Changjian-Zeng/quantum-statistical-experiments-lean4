import QuantumCommon.JdAct

/-! Passing between a physical instrument and a direct-sum output channel. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker
set_option maxHeartbeats 1800000

variable {I J K U V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Apply a single output operator to every Kraus matrix in a branch. -/
def jdAct_post (P : CPMap I J) (L : Matrix K J ℂ) : CPMap I K :=
  ⟨P.krausLen, fun i => L * P.kraus i⟩

theorem jdAct_post_apply (P : CPMap I J) (L : Matrix K J ℂ) (X : Sq I) :
    (jdAct_post P L).apply X = L * P.apply X * Lᴴ := by
  simp only [jdAct_post, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul,
    Matrix.mul_assoc]
  rfl

theorem jdAct_post_sum (P : CPMap I J) (L : Matrix K J ℂ) (h : Lᴴ * L = 1) :
    (jdAct_post P L).krausSum = P.krausSum := by
  change (∑ i, (L * P.kraus i)ᴴ * (L * P.kraus i)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, h, Matrix.one_mul]

/-- A complete binary readout after a channel gives two CP maps whose effects
    sum to the identity on the entire input algebra. -/
theorem jdAct_complete (D : CPTPMap I (J ⊕ K)) :
    (jdAct_post D.toCPMap (fcLeft J K)ᴴ).krausSum +
      (jdAct_post D.toCPMap (fcRight J K)ᴴ).krausSum = 1 := by
  unfold jdAct_post CPMap.krausSum
  dsimp only
  rw [← Finset.sum_add_distrib, ← D.trace_preserving]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc (D.kraus i)ᴴ,
    ← Matrix.mul_assoc (fcLeft J K), ← Matrix.mul_assoc (fcRight J K),
    ← Matrix.mul_add, ← Matrix.add_mul, fcLeft_add_right, Matrix.one_mul]

variable {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {R : Fin 2 → Sq K}
  {p : Fin 2 → ℝ} {W : Fin 2 → Sq U} {T : Fin 2 → Sq V}

/-- The two effects must come from one instrument. No normalization of
    the suboutputs or choice of a row-dependent channel is involved. -/
theorem jdAct_flags_iff {A : Fin 2 → Sq J} {B : Fin 2 → Sq K} :
    Exact Z (fun i => fromBlocks (A i) 0 0 (B i)) ↔
    ∃ P : CPMap I J, ∃ Q : CPMap I K, P.krausSum + Q.krausSum = 1 ∧
      ∀ i, P.apply (Z i) = A i ∧ Q.apply (Z i) = B i := by
  constructor
  · rintro ⟨D,hD⟩
    refine ⟨_, _, jdAct_complete D, fun i => ?_⟩
    have hd : D.toCPMap.apply (Z i) = fromBlocks (A i) 0 0 (B i) := hD i
    rw [jdAct_post_apply, jdAct_post_apply, hd, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, jdAct_left, jdAct_right]
    exact ⟨rfl, rfl⟩
  · rintro ⟨P,Q,ht,h⟩
    have he : (jdAct_post P (fcLeft J K)).krausSum +
        (jdAct_post Q (fcRight J K)).krausSum = 1 := by
      rw [jdAct_post_sum _ _ fcLeft_iso, jdAct_post_sum _ _ fcRight_iso, ht]
    obtain ⟨D,hD⟩ := merge_cp_branches _ _ he
    refine ⟨D, fun i => ?_⟩
    rw [hD, jdAct_post_apply, jdAct_post_apply, (h i).1, (h i).2]
    exact (jdAct_split (A i) (B i)).symm

/-- Continuation directly from a physical binary instrument. -/
theorem jdAct_ofInstrument (P : CPMap I J) (Q : CPMap I K)
    (ht : P.krausSum + Q.krausSum = 1)
    (h : ∀ i, P.apply (Z i) = (p i : ℂ) • Y i ∧
      Q.apply (Z i) = ((1-p i : ℝ) : ℂ) • R i)
    (hs : Exact (fun i => Y i ⊗ₖ W i) T)
    (hf : Exact (fun i => R i ⊗ₖ W i) T) :
    Exact (fun i => Z i ⊗ₖ W i) T :=
  jdAct (p := p) (jdAct_flags_iff.mpr ⟨P,Q,ht,h⟩) hs hf

end QuantumCommon
