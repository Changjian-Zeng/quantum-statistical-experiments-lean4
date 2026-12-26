import QuantumCommon.AngleLossFlags

/-! Orthogonal flags and the operational dimension of a quantum register. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} {D : Fin 2 → Matrix α α ℂ}

theorem qubit_joint_memory_one_iff (h0 : (X 0).PosDef) (h1 : (X 1).PosSemidef)
    (hne : X 0 * X 1 ≠ X 1 * X 0) (hd : ∀ i, (D i).PosSemidef) :
    ViaMemory 1 (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) ↔ D 0 * D 1 = 0 :=
  (memory_rank_iff _ _ _).trans (qubit_joint_rank_one_iff h0 h1 hne hd)

/-- At every positive length the boundary is the same, even if the
auxiliary matrices can vary with the length. -/
theorem qubit_joint_power_one_iff (h0 : (X 0).PosDef) (h1 : (X 1).PosSemidef)
    (hne : X 0 * X 1 ≠ X 1 * X 0) (hd : ∀ i, (D i).PosSemidef) {n : ℕ} (hn : 0 < n) :
    ViaMemory 1 (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i) ↔ D 0 * D 1 = 0 := by
  have hx : ∀ i, (X i).PosSemidef := Fin.forall_fin_two.mpr ⟨h0.posSemidef,h1⟩
  have ht (i) := tensorPowerMat_posSemidef (hx i) n
  constructor
  · intro h
    by_contra hne'
    have hle := qubit_power_memory_lower X 0 1 h0 h1 hne
      (binary_cancel_finite ht hd hne' h)
    omega
  · intro hz
    have hz' : D 1 * D 0 = 0 := by
      simpa only [conjTranspose_mul, (hd 0).isHermitian.eq, (hd 1).isHermitian.eq,
        conjTranspose_zero] using congrArg Matrix.conjTranspose hz
    apply (memory_rank_iff _ _ _).mpr
    apply rankExact_commuting_pair _ (fun i => ((ht i).kronecker (hd i)).isHermitian)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hz, hz']
    ext x y
    simp

/-- One fixed pair of orthogonal flags allows a one-dimensional register at
all positive lengths. Without the flags at least n+1 dimensions are needed. -/
theorem orthogonal_flags_memory_separation :
    (∀ i, (twoPair i).PosDef ∧ (twoPair i).trace = 1) ∧
    twoPair 0 * twoPair 1 ≠ twoPair 1 * twoPair 0 ∧ ¬ ViaMemory 1 twoPair twoPair ∧
    ∃ D : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, IsQuantumState (D i)) ∧ D 0 * D 1 = 0 ∧
      ViaMemory 1 (fun i => twoPair i ⊗ₖ D i) (fun i => twoPair i ⊗ₖ D i) ∧
      ∀ n : ℕ, 0 < n →
        ViaMemory 1 (fun i => tensorPowerMat (twoPair i) n ⊗ₖ D i)
          (fun i => tensorPowerMat (twoPair i) n ⊗ₖ D i) ∧
        ∀ k : ℕ, ViaMemory k (fun i => tensorPowerMat (twoPair i) n)
          (fun i => tensorPowerMat (twoPair i) n) → n + 1 ≤ k := by
  obtain ⟨hp,hn,hr,D,hd,hz,h⟩ := orthogonal_flags_rank_separation
  have h0 := (hp 0).1
  have h1 := (hp 1).1.posSemidef
  exact ⟨hp,hn,fun hm => hr ((memory_rank_iff _ _ _).mp hm),D,hd,hz,
    (memory_rank_iff _ _ _).mpr h,fun n hpos =>
      ⟨(qubit_joint_power_one_iff h0 h1 hn (fun i => (hd i).1) hpos).mpr hz,
        fun _ => qubit_power_memory_lower twoPair 0 1 h0 h1 hn⟩⟩

end QuantumCommon
