import NearOrdinary
import PureBoundary
import CoverComparison

/-! Free target approximation. A single nearby family can satisfy all
the ordinary and auxiliary conditions at once. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker

variable {h a b : ℕ} {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}

def WitnessReturn (X : Fin h → Sq (Fin a)) (Y : Fin h → Sq (Fin b)) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : Fin h → Sq G),
    (∀ i, IsQuantumState (K i)) ∧ CommonWitness K ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

def JointReturn (X : Fin h → Sq (Fin a)) (Y : Fin h → Sq (Fin b)) : Prop :=
  EqualBlocks X Y ∧ CommonReturn X Y ∧ WitnessReturn X Y ∧ CoveredReturn X Y ∧
    PreparedReturn X Y ∧ AtLeastOne X Y

theorem witness_to_covered (h : WitnessReturn X Y) : CoveredReturn X Y := by
  obtain ⟨G,f,d,K,hk,w,g⟩ := h
  exact ⟨G,f,d,K,hk,w.covers,g⟩

variable [Nonempty (Fin h)]

theorem common_to_witness (h : CommonReturn X Y) : WitnessReturn X Y := by
  obtain ⟨G,f,d,K,hk,s,g⟩ := h
  exact ⟨G,f,d,K,hk,commonWitness_of_same_support hk s,g⟩

theorem gain_joint (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (g : StrictGain X Y) (c : CommonReturn X Y) : JointReturn X Y := by
  have w := common_to_witness c
  have r := witness_to_covered w
  have p := (covered_return_iff_prepared_return hx hy).mp r
  obtain ⟨n,m,hn,hm,v⟩ := g
  exact ⟨eventual_equal_of_gain hx hy hn hm v,c,w,r,p,
    fixed_overhead_at_least_one (prepared_overhead hx hy p)⟩

/-- The faithful reset is chosen in the target space, even when each of the
original target rows has a kernel. -/
theorem free_comparison (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    (WeakApprox X Y ↔ FreeNear X Y (JointReturn X)) ∧
    (WeakApprox X Y ↔ FreeNear X Y (EqualBlocks X)) ∧
    (WeakApprox X Y ↔ FreeNear X Y (CommonReturn X)) ∧
    (WeakApprox X Y ↔ FreeNear X Y (WitnessReturn X)) ∧
    (WeakApprox X Y ↔ FreeNear X Y (CoveredReturn X)) ∧
    (WeakApprox X Y ↔ FreeNear X Y (PreparedReturn X)) ∧
    (WeakApprox X Y ↔ FreeNear X Y (AtLeastOne X)) := by
  obtain ⟨j⟩ := ‹Nonempty (Fin h)›
  let _ : Nonempty (Fin b) := by
    by_contra e
    let _ : IsEmpty (Fin b) := not_nonempty_iff.mp e
    have z : Y j = 0 := by ext i; exact isEmptyElim i
    exact zero_ne_one (by simpa only [z,trace_zero] using (hy j).2 : (0:ℂ) = 1)
  let σ := (Fintype.card (Fin b) : ℝ)⁻¹ • (1 : Sq (Fin b))
  have hσ : IsFaithfulState σ := by
    have ne : (Fintype.card (Fin b) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine ⟨PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)),?_⟩
    dsimp only [σ]
    rw [trace_smul,trace_one,← Complex.coe_smul,smul_eq_mul,
      Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀ ne]
  have all (p : WeakApprox X Y) : FreeNear X Y (JointReturn X) := by
    apply (free_near_iff_frequently X Y _).mpr
    apply (mixedRows_limit Y σ).frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    have q := mixedRows_faithful hy hσ ht
    have hz i := (q i).isQuantumState
    have g := (weak_approx_iff_mix hx hy hσ).mp p t ht
    exact ⟨hz,gain_joint hx hz g (strict_common_return hx q g)⟩
  have test (P : (Fin h → Sq (Fin b)) → Prop)
      (f : ∀ Z, JointReturn X Z → P Z)
      (u : ∀ Z, (∀ i, IsQuantumState (Z i)) → P Z → FixedOverhead X Z) :
      WeakApprox X Y ↔ FreeNear X Y P :=
    ⟨fun p => (all p).mono (fun Z _ => f Z),free_near_to_weak hx u⟩
  exact ⟨test _ (fun _ v => v) (fun _ hz v => overhead_of_equal hz v.1),
    test _ (fun _ v => v.1) (fun _ hz => overhead_of_equal hz),
    test _ (fun _ v => v.2.1) (fun _ hz v =>
      covered_overhead hx hz (witness_to_covered (common_to_witness v))),
    test _ (fun _ v => v.2.2.1) (fun _ hz v => covered_overhead hx hz (witness_to_covered v)),
    test _ (fun _ v => v.2.2.2.1) (fun _ hz => covered_overhead hx hz),
    test _ (fun _ v => v.2.2.2.2.1) (fun _ hz => prepared_overhead hx hz),
    (free_near_at_least_one_iff_weak hx hσ).symm⟩

end QuantumCommon
