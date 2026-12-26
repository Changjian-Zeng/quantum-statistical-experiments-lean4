import ReadLimit

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {r R : ℝ} {a b : ℕ}

def SquareRate (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq O) (R : ℝ) : Prop :=
  ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → R * atG Y u v ≤ atG Z u v

theorem square_factor (hy : ∀ i, IsQuantumState (Y i)) (ny : Y 0 * Y 1 ≠ 0)
    (h : SquareRate Z Y R) (le : (b:ℝ) ≤ R * a) : AtCompare Z Y a b := by
  intro u v hu hv
  have pos := (atG_read hy ny).nonneg hy hu hv
  calc
    (b:ℝ) * atG Y u v ≤ R * a * atG Y u v := mul_le_mul_of_nonneg_right le pos
    _ = a * (R * atG Y u v) := by ring
    _ ≤ a * atG Z u v := mul_le_mul_of_nonneg_left (h u v hu hv) (Nat.cast_nonneg a)

theorem square_ratio (hy : ∀ i, IsQuantumState (Y i)) (ny : Y 0 * Y 1 ≠ 0)
    (h : SquareRate Z Y R) (ha : 0 < a) (lt : (b:ℝ)/a < R) : AtCompare Z Y a b :=
  square_factor hy ny h ((div_lt_iff₀ (Nat.cast_pos.mpr ha)).mp lt).le

theorem square_pair (hy : ∀ i, IsQuantumState (Y i)) (ny : Y 0 * Y 1 ≠ 0)
    (h : SquareRate Z Y R) (hr : 0 ≤ r) (lt : r < R) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ r*a < b ∧ (b:ℝ) < R*a ∧ AtCompare Z Y a b := by
  obtain ⟨a,b,ha,hb,lo,hi⟩ := rate_pair hr lt
  exact ⟨a,b,ha,hb,lo,hi,square_factor hy ny h hi.le⟩

end JointGrid
#print axioms JointGrid.SquareRate
#print axioms JointGrid.square_factor
#print axioms JointGrid.square_ratio
#print axioms JointGrid.square_pair
