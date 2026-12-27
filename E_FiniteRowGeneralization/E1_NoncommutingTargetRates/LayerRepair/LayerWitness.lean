import LayerNeighborhood

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal Classical

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y V U : ι → Sq J} {τ : Sq J} {j : ι}

omit [DecidableEq J] in
theorem line_dimension (h : IsQuantumState τ) : Nonempty J := by
  by_contra e
  let _ : IsEmpty J := not_nonempty_iff.mp e
  have z : τ = 0 := by ext i; exact isEmptyElim i
  exact zero_ne_one (by simpa only [z,trace_zero] using h.2 : (0:ℂ) = 1)

theorem line_faithful (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    IsFaithfulState ((Fintype.card J : ℝ)⁻¹ • (1 : Sq J)) := by
  have ne : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)),?_⟩
  rw [trace_smul,trace_one,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,inv_mul_cancel₀ ne]

variable {h a b : ℕ} {A : Fin h → Sq (Fin a)} {B : Fin h → Sq (Fin b)}

theorem anchor_repair_near (hx : ∀ i, IsQuantumState (A i))
    (hy : ∀ i, IsQuantumState (B i)) (j : Fin h) :
    NearbyBlocks B j (LocalRepair A B j) := by
  let _ := line_dimension (hy j)
  exact fun _ he => layer_neighborhood hx hy j (line_faithful (Fin b)) he

/-- The target perturbation is chosen once for each tolerance and leaves
the designated row unchanged. No common support condition is needed. -/
theorem layer_witness (hx : ∀ i, IsQuantumState (A i))
    (hy : ∀ i, IsQuantumState (B i)) (j : Fin h) :
    (1 ≤ anchorRate A B j ↔ NearbyBlocks B j (StrictGain A)) ∧
    (1 ≤ anchorRate A B j ↔ NearbyBlocks B j (EqualBlocks A)) ∧
    (1 ≤ anchorRate A B j ↔ NearbyBlocks B j (PreparedReturn A)) ∧
    (1 ≤ anchorRate A B j ↔ NearbyBlocks B j (CoveredReturn A)) ∧
    (1 ≤ anchorRate A B j ↔ NearbyBlocks B j (AtLeastOne A)) ∧
    (1 ≤ anchorRate A B j ↔ NearbyBlocks B j (fun Z =>
      ∃ n, 0 < n ∧ reducedBlocks A Z n (n+1))) :=
  repair_comparison hx (anchor_repair_near hx hy j)

theorem layer_consecutive (hx : ∀ i, IsQuantumState (A i))
    (hy : ∀ i, IsQuantumState (B i)) (j : Fin h) :
    1 ≤ anchorRate A B j ↔ NearbyBlocks B j (fun Z =>
      ∃ n, 0 < n ∧ reducedBlocks A Z n n ∧ reducedBlocks A Z (n+1) (n+1)) :=
  (layer_witness hx hy j).2.1.trans (anchor_consecutive hx j)

end QuantumCommon
