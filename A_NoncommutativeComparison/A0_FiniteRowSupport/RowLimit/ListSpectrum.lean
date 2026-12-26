import SpectralPublic

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists CatalystCenterPetz
open scoped ENNReal Classical
set_option maxHeartbeats 1800000
variable {T A B : Type} [Fintype T] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Every term is a test of normalized finite tables on one maximal list. -/
def formula (X Y : Table T) : ℝ≥0∞ :=
  ⨅ j : Family (fun i => diagLaw (X.row i)),
    testRate (restrict X j.val) (restrict Y j.val)

theorem rate (X Y : Table T) :
    asymptoticRateOf (stochastic X.row Y.row) = formula X Y := by
  rw [classical_rate X.row Y.row X.nonneg X.norm Y.nonneg Y.norm]
  apply iInf_congr
  intro j
  exact (words_rate (restrict X j.val) (restrict Y j.val)).trans
    (table_rate (shared_restrict X j) (restrict Y j.val))

def finiteTable (x : T → A → ℝ) (h : ∀ i a, 0 ≤ x i a) (s : ∀ i, ∑ a, x i a = 1) :
    Table T where
  I := A
  row := x
  nonneg := h
  norm := s

theorem classical (x : T → A → ℝ) (y : T → B → ℝ) (hx : ∀ i a, 0 ≤ x i a)
    (sx : ∀ i, ∑ a, x i a = 1) (hy : ∀ i b, 0 ≤ y i b) (sy : ∀ i, ∑ b, y i b = 1) :
    asymptoticRateOf (stochastic x y) =
      formula (finiteTable x hx sx) (finiteTable y hy sy) :=
  rate (finiteTable x hx sx) (finiteTable y hy sy)

theorem diagonal (x : T → A → ℝ) (y : T → B → ℝ) (hx : ∀ i a, 0 ≤ x i a)
    (sx : ∀ i, ∑ a, x i a = 1) (hy : ∀ i b, 0 ≤ y i b) (sy : ∀ i, ∑ b, y i b = 1) :
    asymptoticRateOf (plainBlocks (fun i => diagLaw (x i)) (fun i => diagLaw (y i))) =
      formula (finiteTable x hx sx) (finiteTable y hy sy) := by
  rw [stochastic_eq]
  exact classical x y hx sx hy sy

end ListSpectrum

#print axioms ListSpectrum.formula
#print axioms ListSpectrum.rate
#print axioms ListSpectrum.finiteTable
#print axioms ListSpectrum.classical
#print axioms ListSpectrum.diagonal
