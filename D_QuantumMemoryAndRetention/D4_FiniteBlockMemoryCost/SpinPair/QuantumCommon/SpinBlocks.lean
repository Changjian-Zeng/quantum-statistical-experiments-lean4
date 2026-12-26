import QuantumCommon.SpinEquivalence
import QuantumCommon.SpinAssemble
import QuantumCommon.SpinNearBlocks

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


abbrev SpinBlocks (n : ℕ) :=
  ∀ b : Fin (n/2+1), Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ

abbrev SpinPieces (n m r : ℕ) :=
  ∀ (b : Fin (n/2+1)) (t : Fin (m/2+1)), Fin r →
    Matrix (Fin (m-2*t.val+1)) (Fin (n-2*b.val+1)) ℂ

variable {I : Type} {n m r k : ℕ}

def spinProcess (L : SpinPieces n m r) (D : SpinBlocks n) : SpinBlocks m :=
  fun t => ∑ b, ∑ j, L b t j * D b * (L b t j)ᴴ

def spinCover (D E : SpinBlocks m) (ε : ℝ) : Prop :=
  ∃ F : SpinBlocks m, (∀ t, (F t).PosSemidef) ∧
    (∑ t, (F t).trace.re) ≤ ε ∧ ∀ t, D t ≤ E t + F t

def spinLocal (k : ℕ) (D : I → SpinBlocks n) (E : I → SpinBlocks m) (ε : I → ℝ) : Prop :=
  ∃ r : ℕ, ∃ L : SpinPieces n m r,
    (∀ b t j, (L b t j).rank ≤ k) ∧
    (∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1) ∧
    ∀ i, spinCover (spinProcess L (D i)) (E i) (ε i)

theorem spin_cut (K : CPTPMap (spinSpace n) (spinSpace m)) (D : SpinBlocks n)
    (E : SpinBlocks m) {ε : ℝ}
    (he : spinNear (K.apply (blockDiagonal' D)) (blockDiagonal' E) ε) :
    spinCover (spinProcess (spinSlice K) D) E ε := by
  obtain ⟨ht,hd,he⟩ := he
  obtain ⟨F,hf,hb,hx⟩ := spin_error_part _ _ hd ht he
  refine ⟨fun t => (spinSeat m t)ᴴ * F * spinSeat m t,
    fun t => hf.conjTranspose_mul_mul_same _, (spin_seat_trace F).trans_le hb,fun t => ?_⟩
  have hh := (Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr hx)).conjTranspose_mul_mul_same (spinSeat m t)
  have hy := hh.nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    spin_slice_apply, Matrix.mul_assoc _ (blockDiagonal' E), spin_seat_action,
    ← Matrix.mul_assoc _ _ (E t), spin_seat_unit, Matrix.one_mul] at hy
  exact sub_nonneg.mp hy

theorem spin_task_cut (D : I → SpinBlocks n) (E : I → SpinBlocks m) (ε : I → ℝ)
    (hh : spinTask k (fun i => blockDiagonal' (D i)) (fun i => blockDiagonal' (E i)) ε) :
    spinLocal k D E ε := by
  obtain ⟨K,hk,he⟩ := hh
  exact ⟨K.krausLen,spinSlice K,spin_slice_rank K hk,spin_slice_full K,
    fun i => spin_cut K _ _ (he i)⟩

end QuantumCommon
