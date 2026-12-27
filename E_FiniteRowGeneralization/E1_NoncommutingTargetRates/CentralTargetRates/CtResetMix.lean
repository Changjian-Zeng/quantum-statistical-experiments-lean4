import CtResetWeights

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

scoped notation "SlotWeight" => (fun {τ K L : Type} [Fintype K]
    (Y : τ → Sq K) (B : L → Sq K) (ε : ℝ) (i : τ) (a : L) =>
  (1-ε) * SlotDim (B a * Y i) + ε * ((Fintype.card K : ℝ)⁻¹ * SlotDim (B a)))

theorem noisy_cut (hs : Slots Y B) (i : T) (a : D) (ε : ℝ) :
    B a * mixedRows Y (WhiteState J) (1-ε) i * B a =
      B a * mixedRows Y (WhiteState J) (1-ε) i := by
  simp only [mixedRows,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
    Matrix.smul_mul,hs.idem,Matrix.mul_assoc,← hs.comm]
  rw [← Matrix.mul_assoc,hs.idem]

theorem noisy_trace (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    (i : T) (a : D) (ε : ℝ) :
    (B a * mixedRows Y (WhiteState J) (1-ε) i).trace = (SlotWeight Y B ε i a : ℂ) := by
  have ht := dim_trace (block_positive hs hy i a)
  have hu := dim_trace (slot_positive hs a)
  dsimp only at ht hu ⊢
  rw [mixedRows,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_smul,trace_smul,trace_smul,ht,hu,sub_sub_cancel]
  simp [Complex.real_smul]

theorem noisy_sum [Nonempty J] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    (i : T) (ε : ℝ) :
    ∑ a, SlotWeight Y B ε i a = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← noisy_trace hs hy]
  rw [← trace_sum,← Matrix.sum_mul,hs.sum,Matrix.one_mul,mixedRows,trace_add,trace_smul,
    trace_smul,(hy i).2,(white_faithful J).2,← add_smul,add_sub_cancel,one_smul,
    Complex.ofReal_one]

theorem noisy_pos [Nonempty J] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (i : T) (a : D) :
    0 < SlotWeight Y B ε i a := by
  have ht := (slot_dims hs a).1
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith)
    (posSemidef_trace_re_nonneg (block_positive hs hy i a))) (by positivity)

theorem noisy_lower (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (i : T) (a : D) :
    SlotDim (B a * Y i) / 2 ≤ SlotWeight Y B ε i a := by
  have ht := (slot_dims hs a).1
  have hv : 0 ≤ SlotDim (B a * Y i) := posSemidef_trace_re_nonneg (block_positive hs hy i a)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  nlinarith

theorem conditional_state [Nonempty J] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (i : T) (a : D) :
    let M := B a * mixedRows Y (WhiteState J) (1-ε) i
    let z := SlotWeight Y B ε i a
    let R := z⁻¹ • M
    IsQuantumState R ∧ B a * R = R ∧ M = (z : ℂ) • R := by
  intro M z R
  have hz : 0 < z := noisy_pos hs hy he he' i a
  have hp : M.PosSemidef := by
    have h := (mixedRows_faithful hy (white_faithful J)
      (b := 1-ε) ⟨by linarith,by linarith⟩ i).1.posSemidef.mul_mul_conjTranspose_same (B a)
    rwa [hs.adj,noisy_cut hs] at h
  have ht : M.trace = (z : ℂ) := noisy_trace hs hy i a _
  refine ⟨⟨hp.smul (by positivity),?_⟩,?_,?_⟩
  · unfold R
    rw [trace_smul,ht,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast hz.ne')]
  · unfold R M
    rw [Matrix.mul_smul,← Matrix.mul_assoc,hs.idem]
  · rw [Complex.coe_smul,smul_inv_smul₀ hz.ne']

end CentralTargetRates
