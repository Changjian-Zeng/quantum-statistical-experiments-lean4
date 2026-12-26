import SupportRateNormalizeMeet
import WeakGram

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert WordFixed
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I G D : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype D] [DecidableEq D]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {K : Fin 2 → Sq D} {n m : ℕ}

theorem normalize_fixed (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hk : ∀ i, IsQuantumState (K i)) (hn : K 0 * K 1 ≠ 0) (p : fixedBlocks Z B K n m) :
    ∃ L : Fin 2 → Sq (D ⊕ D), (∀ i, IsQuantumState (L i)) ∧ HasMeet L ∧
      fixedBlocks Z B L n m := by
  obtain ⟨U, t, _, u, c, meet⟩ := normalized_frames hk hn
  refine ⟨fun i => U i * K i * (U i)ᴴ, ?_, meet, ?_⟩
  · intro i
    exact ⟨(hk i).1.mul_mul_conjTranspose_same (U i),
      by rw [Matrix.trace_mul_cycle, u, Matrix.one_mul, (hk i).2]⟩
  · exact normalize_exact (X := fun i => tensorPowerMat (Z i) n)
      (Y := fun i => tensorPowerMat (B i) m)
      (fun i => tensorPowerMat_isQuantumState (hz i) n)
      (fun i => tensorPowerMat_isQuantumState (hy i) m) hk U u t c p

theorem normalize_overlap (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (p : overlapBlocks Z B n m) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (L : Fin 2 → Sq D),
      (∀ i, IsQuantumState (L i)) ∧ HasMeet L ∧ fixedBlocks Z B L n m := by
  obtain ⟨D, f, d, A, B', ha, hb, hn, t⟩ := p
  have hk : ∀ i, IsQuantumState (binaryRows A B' i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  obtain ⟨L, hl, z, r⟩ := normalize_fixed hz hy hk hn t
  exact ⟨D ⊕ D, inferInstance, inferInstance, L, hl, z, r⟩

end ArcRates
#print axioms ArcRates.normalize_fixed
#print axioms ArcRates.normalize_overlap
