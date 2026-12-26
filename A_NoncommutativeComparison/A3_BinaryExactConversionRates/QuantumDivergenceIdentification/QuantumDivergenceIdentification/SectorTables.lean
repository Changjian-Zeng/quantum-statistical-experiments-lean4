import QuantumDivergenceIdentification.RatioThresholds

noncomputable section
namespace QuantumDivergenceIdentification
open Matrix QuantumCommon QCert BlockDiagMemory NestTensor Set WordFixed ArcOrder
open scoped MatrixOrder ComplexOrder ENNReal

/-- The two charts for reversed supports exchange the rows at both ends. -/
def physicalRatios (r : Region) (x y : Rows) : Set ℝ :=
  let u := Classical.choice (charts_exist x.val)
  let v := Classical.choice (charts_exist y.val)
  let u' := Classical.choice (charts_exist (swapPair x.val))
  let v' := Classical.choice (charts_exist (swapPair y.val))
  match r with
  | .S => equalValues u v u' v' x.state y.state
  | .L => properValues u v x.state y.state
  | .R => properValues u' v' (swap_state x.state) (swap_state y.state)
  | .J => allRatios u v x.state y.state
  | .N => SlopeForms.squareValues x.val y.val
  | _ => ∅

theorem shape_equal {p : Profile} (sh : shape p = .S) :
    p.2.1 ∧ p.2.2.1 := by
  unfold shape at sh
  split_ifs at sh
  simp_all

theorem shape_left {p : Profile} (sh : shape p = .L) :
    p.2.1 ∧ ¬ p.2.2.1 := by
  unfold shape at sh
  split_ifs at sh
  simp_all

theorem shape_right {p : Profile} (sh : shape p = .R) :
    ¬ p.2.1 ∧ p.2.2.1 := by
  unfold shape at sh
  split_ifs at sh
  simp_all

/-- On each of the five nontrivial sectors the formula uses an extended
infimum. In particular it applies to a target with two identical rows. -/
theorem sector_span (x y : Rows) (h : shape (profile x) ≠ .T)
    (k : shape (profile x) ≠ .O) (mem : profile x ≤ profile y) :
    NestOrder.span R (place x) (place y) =
      sInf (ENNReal.ofReal '' physicalRatios (shape (profile x)) x y) := by
  let u := Classical.choice (charts_exist x.val)
  let v := Classical.choice (charts_exist y.val)
  let u' := Classical.choice (charts_exist (swapPair x.val))
  let v' := Classical.choice (charts_exist (swapPair y.val))
  have rate := (NestTensor.physical x.state y.state).symm
  have tests := (profile_moves x y).mpr mem
  cases sh : shape (profile x) with
  | T => exact (h sh).elim
  | O => exact (k sh).elim
  | N => exact square_span x y sh mem
  | J => exact joint_span x y sh mem u v
  | S =>
    obtain ⟨p,q⟩ := shape_equal sh
    exact rate.trans (PinnedRates.equal_optimum x.state y.state u v u' v'
      (le_antisymm p q) (le_antisymm (tests.2.1 0 1 p) (tests.2.1 1 0 q))).rate
  | L =>
    obtain ⟨p,q⟩ := shape_left sh
    exact rate.trans (PinnedRates.proper_optimum x.state y.state u v
      (lt_of_le_not_ge p q) (tests.2.1 0 1 p)).rate
  | R =>
    obtain ⟨p,q⟩ := shape_right sh
    have lt : LinearMap.range (x.val 1).mulVecLin < LinearMap.range (x.val 0).mulVecLin :=
      lt_of_le_not_ge q p
    have rev : LinearMap.range (swapPair x.val 0).mulVecLin <
        LinearMap.range (swapPair x.val 1).mulVecLin := by
      simpa only [swapPair,Equiv.swap_apply_left,Equiv.swap_apply_right] using lt
    have e := (PinnedRates.proper_optimum (swap_state x.state) (swap_state y.state) u' v'
      rev (anchor_swap (tests.2.1 1 0 q))).rate
    rw [swap_blocks] at e
    exact rate.trans e

end QuantumDivergenceIdentification
