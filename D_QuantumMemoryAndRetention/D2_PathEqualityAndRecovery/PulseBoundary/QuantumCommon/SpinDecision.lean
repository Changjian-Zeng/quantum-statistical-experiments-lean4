import QuantumCommon.SpinBlocks

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {I : Type} {n m k : ℕ}

theorem spin_local_iff (D : I → SpinBlocks n) (E : I → SpinBlocks m) (ε : I → ℝ)
    (hd : ∀ i, IsQuantumState (blockDiagonal' (D i)))
    (he : ∀ i, IsQuantumState (blockDiagonal' (E i))) :
    spinTask k (fun i => blockDiagonal' (D i)) (fun i => blockDiagonal' (E i)) ε ↔
      spinLocal k D E ε := by
  refine ⟨spin_task_cut D E ε,?_⟩
  rintro ⟨r,L,hr,hf,h⟩
  obtain ⟨K,hk,ha⟩ := spin_assemble L hr hf
  refine ⟨K,hk,fun i => ?_⟩
  have hx : (K.apply (blockDiagonal' (D i)) - blockDiagonal' (E i)).IsHermitian :=
    (K.apply_posSemidef (hd i).1).isHermitian.sub (he i).1.isHermitian
  have ht : (K.apply (blockDiagonal' (D i))).trace.re = (blockDiagonal' (E i)).trace.re := by
    rw [K.apply_trace,(hd i).2,(he i).2]
  rw [ha] at hx ht ⊢
  exact (spin_near_blocks (spinProcess L (D i)) (E i) hx ht).mpr (h i)

def spinImages (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : SpinBlocks n :=
  fun b => (spinMult n b.val : ℂ) • ((A.det ^ b.val) • spinSym A (n-2*b.val))

theorem spin_image_state (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : IsQuantumState A) (n : ℕ) :
    IsQuantumState (spinImage A n) := by
  obtain ⟨Φ,_,hh⟩ := spin_universal n
  rw [← (hh _ ha.1.isHermitian).1]
  have hy := tensorPowerMat_isQuantumState ha n
  exact ⟨Φ.apply_posSemidef hy.1,by rw [Φ.apply_trace,hy.2]⟩

theorem spin_decision (A B : I → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) (ε : I → ℝ) :
    spinTask k (fun i => tensorPowerMat (A i) n) (fun i => tensorPowerMat (B i) m) ε ↔
      spinLocal k (fun i => spinImages (A i) n) (fun i => spinImages (B i) m) ε :=
  (spin_task_iff A B (fun i => (ha i).1.isHermitian) (fun i => (hb i).1.isHermitian) ε).trans
    (spin_local_iff _ _ _ (fun i => spin_image_state _ (ha i) n)
      (fun i => spin_image_state _ (hb i) m))

theorem spin_task_raw (A B : I → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) (ε : I → ℝ) :
    (∃ K : CPTPMap (Fin n → Fin 2) (Fin m → Fin 2),
      (∀ j, (K.kraus j).rank ≤ k) ∧ ∀ i,
      (∑ l, |((K.apply_posSemidef (tensorPowerMat_isQuantumState (ha i) n).1).isHermitian.sub
        (tensorPowerMat_isQuantumState (hb i) m).1.isHermitian).eigenvalues l|)/2 ≤ ε i) ↔
    spinLocal k (fun i => spinImages (A i) n) (fun i => spinImages (B i) m) ε := by
  rw [← spin_decision A B ha hb]
  constructor
  · rintro ⟨K,hk,h⟩
    refine ⟨K,hk,fun i => ⟨?_,_,h i⟩⟩
    rw [K.apply_trace,(tensorPowerMat_isQuantumState (ha i) n).2,
      (tensorPowerMat_isQuantumState (hb i) m).2]
  · rintro ⟨K,hk,h⟩
    exact ⟨K,hk,fun i => (h i).2.elim fun _ hi => hi⟩

end QuantumCommon
