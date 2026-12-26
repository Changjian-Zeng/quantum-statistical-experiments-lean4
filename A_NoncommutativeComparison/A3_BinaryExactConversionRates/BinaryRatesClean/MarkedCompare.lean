import ChannelRate

noncomputable section
namespace TernaryLift
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U]

/-- Group the signal copies and discard only the additional input registers.
The auxiliary state and its multiplicity are unchanged. -/
theorem mark_supply {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {a b N j : ℕ} (hz : ∀ i, IsQuantumState (Z i)) (hn : 0 < N)
    (h : JdSupply Z R Y a b) :
    JdSupply (fcBlock Z (N*a+j)) R (fcBlock Y (N*b)) 1 1 := by
  intro c hc
  obtain ⟨M,hM,e⟩ := h (c*N) (Nat.mul_pos hc hn)
  refine ⟨M,hM,?_⟩
  rw [Nat.mul_one]
  rw [show c*N*M*a = c*M*(N*a) by ring, show c*N*M*b = c*M*(N*b) by ring] at e
  have drop : Exact (fcBlock (fcBlock Z (N*a+j)) (c*M)) (fcBlock Z (c*M*(N*a))) :=
    exact_trans (jdNest Z (c*M) (N*a+j)).1 (discard_power Z (fun i => (hz i).2)
      (Nat.mul_le_mul_left (c*M) (Nat.le_add_right (N*a) j)))
  exact exact_trans (exact_kron (exact_id (fcBlock R M)) drop)
    (exact_trans e (jdNest Y (c*M) (N*b)).2)

/-- The original comparison suffices at all grouped lengths with surplus input. -/
theorem mark_compare [Nonempty G] {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    {a b N j : ℕ} (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < N) (hcmp : AtCompare Z Y a b) :
    AtCompare (fcBlock Z (N*a+j)) (fcBlock Y (N*b)) 1 1 := by
  have ht : 0 < (1/2:ℝ) := by norm_num
  have hu : (1/2:ℝ) < 1 := by norm_num
  apply (atCompare_supply (fcBlock_state hz _) (fcBlock_state hy _)
    (atAngle_tensor_pair hnz _) (atAngle_tensor_pair hny _) ht hu Nat.one_pos Nat.one_pos).mp
  exact mark_supply hz hn ((atCompare_supply hz hy hnz hny ht hu ha hb).mpr hcmp)

end TernaryLift
#print axioms TernaryLift.mark_supply
#print axioms TernaryLift.mark_compare
