import PhaseRateVoid

noncomputable section
namespace ArcRates
open ArcForms SlopeForms JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
open WindowBridge

variable (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) (no : ¬ HasMeet Z)
    {R r : ℝ}

include hz hy hnz hny no

theorem void_rate (sq : SquareRate Z B R) (hr : 0 ≤ r) (lt : r < R) :
    EventuallyFloor (plainBlocks Z B) r := by
  let : Nonempty G := by
    by_contra he
    let : IsEmpty G := not_nonempty_iff.mp he
    exact hny (by ext i; exact isEmptyElim i)
  obtain ⟨u⟩ := charts_exist Z
  let : IsEmpty u.F := void_chart no u
  obtain ⟨a,b,ha,hb,lo,_,cmp⟩ := square_pair hy hny sq hr lt
  have cmp' : AtCompare (fcBlock Z a) (fcBlock B b) 1 1 := by
    intro x y hx hy'
    rw [Nat.cast_one,one_mul,one_mul,square_power hy hny b hx hy',square_power hz hnz a hx hy']
    exact cmp x y hx hy'
  let : IsEmpty (blockChart u a).F := ⟨fun f => isEmptyElim (f ⟨0,ha⟩)⟩
  exact ungroup hz hy ha hb hr lo fun _ =>
    void_unit (fcBlock_state hz a) (fcBlock_state hy b)
      (atAngle_tensor_pair hnz a) (atAngle_tensor_pair hny b) (blockChart u a) cmp'

theorem void_exact (ne : (squareValues Z B).Nonempty) :
    IsLUB (blockSlopes (plainBlocks Z B)) (sInf (squareValues Z B)) ∧
    IsLUB (eventualRates (plainBlocks Z B)) (sInf (squareValues Z B)) ∧
    Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 (sInf (squareValues Z B))) := by
  obtain ⟨nn,sq,t⟩ := square_infimum hz hnz ne
  exact strict_limit (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
    nn (square_bound hz hy hnz hny t) (fun _ => void_rate hz hy hnz hny no sq)

theorem void_strict_iff (nn : 0 ≤ R) :
    (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r) ↔ SquareRate Z B R :=
  ⟨strict_square hz hy hnz hny nn,fun sq _ => void_rate hz hy hnz hny no sq⟩

theorem void_all_iff :
    (∀ r : ℝ, 0 ≤ r → EventuallyFloor (plainBlocks Z B) r) ↔ squareValues Z B = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let a := max x 0 + 1
    have p : 0 ≤ a := add_nonneg (le_max_right _ _) zero_le_one
    have k : x < a := (le_max_left x 0).trans_lt (lt_add_one _)
    exact k.not_ge (square_lower (square_eventual hz hy hnz hny (h a p)) hx)
  · intro z r hr
    have sq := square_of_lower (B:=B) hz hnz (add_nonneg hr zero_le_one) (by simp [z])
    exact void_rate hz hy hnz hny no sq hr (lt_add_one _)

end ArcRates
#print axioms ArcRates.void_rate
#print axioms ArcRates.void_exact
#print axioms ArcRates.void_strict_iff
#print axioms ArcRates.void_all_iff