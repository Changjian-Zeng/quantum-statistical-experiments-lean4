import CtReset
import CtRead

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

scoped notation "WhiteState" => (fun (K : Type) [Fintype K] [DecidableEq K] =>
  (Fintype.card K : ℝ)⁻¹ • (1 : Sq K))

scoped notation "SlotDim" => (fun {K : Type} [Fintype K] (P : Sq K) =>
  Complex.re (Matrix.trace P))

scoped notation "SlotWhite" => (fun {K : Type} [Fintype K] (P : Sq K) =>
  (SlotDim P)⁻¹ • P)

theorem white_faithful (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] :
    IsFaithfulState (WhiteState K) := by
  refine ⟨Matrix.PosDef.one.smul (by positivity),?_⟩
  dsimp only
  rw [trace_smul,trace_one,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  exact inv_mul_cancel₀ (by positivity)

omit [DecidableEq J] in
theorem dim_trace {A : Sq J} (h : A.PosSemidef) :
    A.trace = (SlotDim A : ℂ) := by
  exact Complex.ext rfl (posSemidef_trace_im_zero h)

omit [DecidableEq J] in
theorem dim_pos {A : Sq J} (h : A.PosSemidef) (hn : A ≠ 0) :
    0 < SlotDim A := by
  refine (posSemidef_trace_re_nonneg h).lt_of_ne ?_
  intro hz
  apply hn
  apply h.trace_eq_zero_iff.mp
  rw [dim_trace h]
  simp [← hz]

theorem block_positive (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i)) (i : T) (a : D) :
    (B a * Y i).PosSemidef := by
  have h := (hy i).1.mul_mul_conjTranspose_same (B a)
  rwa [hs.adj,Matrix.mul_assoc,← hs.comm,← Matrix.mul_assoc,hs.idem] at h

theorem slot_white (hs : Slots Y B) (a : D) :
    IsQuantumState (SlotWhite (B a)) :=
  normalized_projection (dim_pos (slot_positive hs a) (hs.ne a))
    (dim_trace (slot_positive hs a)) (hs.adj a) (hs.idem a)

theorem slot_dims (hs : Slots Y B) (a : D) :
    0 < SlotDim (B a) ∧ SlotDim (B a) ≤ Fintype.card J := by
  refine ⟨dim_pos (slot_positive hs a) (hs.ne a),?_⟩
  have h : ∑ b, SlotDim (B b) = (Fintype.card J : ℝ) := by
    dsimp only
    rw [← Complex.re_sum,← trace_sum,hs.sum,trace_one,Complex.natCast_re]
  rw [← h]
  exact single_le_sum (f := fun b => SlotDim (B b))
    (fun b _ => posSemidef_trace_re_nonneg (slot_positive hs b)) (mem_univ a)

theorem slot_prior (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i)) (i : T) :
    ∑ a, SlotDim (B a * Y i) = 1 := by
  dsimp only
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,hs.sum,Matrix.one_mul,(hy i).2,Complex.one_re]

theorem active_floor [Fintype T] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ p : ℝ, 0 < p ∧ ∀ i a, B a * Y i ≠ 0 → 2*p ≤ SlotDim (B a * Y i) := by
  have h : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ i a, B a * Y i ≠ 0 → 2*p ≤ SlotDim (B a * Y i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    by_cases hn : B a * Y i ≠ 0
    · have hp := dim_pos (block_positive hs hy i a) hn
      filter_upwards [(eventually_lt_nhds (show 0 < SlotDim (B a * Y i)/2 by linarith)).filter_mono
        nhdsWithin_le_nhds] with p hp' _
      linarith
    exact Eventually.of_forall fun _ h => (hn h).elim
  exact ((show ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p from self_mem_nhdsWithin).and h).exists

end CentralTargetRates
