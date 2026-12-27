import SymmetricStrip
import BoundaryHeight
import ReciprocalWeight

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ} {P : ℝ → Space d}

def edgeField (P : ℝ → Space d) (w : ℂ) : Space d :=
  if 0 < w.re then P (boundaryHeight w)
  else if w.re < 0 then (P (boundaryHeight w))⁻¹ else 1

def circleData (P : ℝ → Space d) (t : BoundaryCircle) := edgeField P (fourier 1 t)

theorem edge_right (P : ℝ → Space d) (u : ℝ) :
    edgeField P (stripCoordinate (1 + Complex.I * u)) = P u := by
  rw [edgeField,ite_eq_left (strip_height u).1,(strip_height u).2]

theorem edge_left (P : ℝ → Space d) (u : ℝ) :
    edgeField P (stripCoordinate (-1 + Complex.I * u)) = (P u)⁻¹ := by
  rw [edgeField,ite_eq_right (not_lt.mpr (strip_height_left u).1.le),
    ite_eq_left (strip_height_left u).1,(strip_height_left u).2]

theorem edge_mirror (hp : ∀ u, (P u).PosDef) : mirrorWeight (circleData P) := by
  have hh (w : ℂ) : boundaryHeight (-conj w) = boundaryHeight w := by simp [boundaryHeight]
  refine Eventually.of_forall fun t => ?_
  rw [circleData,circleData,mirror_character,edgeField,edgeField,hh,Complex.neg_re,
    Complex.conj_re]
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (hp (boundaryHeight (fourier 1 t))).isUnit
  rcases lt_trichotomy 0 (fourier 1 t).re with h|h|h
  · rw [ite_eq_left h,ite_eq_right (by linarith),ite_eq_left (by linarith),Matrix.mul_nonsing_inv _ hi]
  · rw [← h,neg_zero,ite_eq_right (lt_irrefl (0:ℝ)),ite_eq_right (lt_irrefl (0:ℝ)),Matrix.one_mul]
  rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,ite_eq_left (by linarith),Matrix.nonsing_inv_mul _ hi]

theorem edge_measurable (hm : Measurable P) (hp : ∀ u, (P u).PosDef) :
    Measurable (edgeField P) := by
  have h := reciprocal_measurable hm hp
  have f : Measurable Complex.re := Complex.continuous_re.measurable
  exact Measurable.ite (measurableSet_lt measurable_const f) (hm.comp boundaryHeight_measurable)
    (Measurable.ite (measurableSet_lt f measurable_const) (h.comp boundaryHeight_measurable)
      measurable_const)

theorem scalar_order {a b : ℝ} (h : a ≤ b) :
    a • (1 : Space d) ≤ b • (1 : Space d) := by
  rw [← sub_nonneg,← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr h) zero_le_one

theorem edge_weight (hm : Measurable P) (ha : 0 < a) (hb : 0 < b)
    (lo : ∀ u, a • (1 : Space d) ≤ P u) (up : ∀ u, P u ≤ b • (1 : Space d)) :
    CircleWeight (circleData P) (min 1 (min a b⁻¹)) (max 1 (max b a⁻¹)) := by
  have hp (u) := fiber_pos ha (lo u)
  have hx (w : ℂ) :
      min 1 (min a b⁻¹) • (1 : Space d) ≤ edgeField P w ∧
      edgeField P w ≤ max 1 (max b a⁻¹) • (1 : Space d) := by
    unfold edgeField
    split
    · exact ⟨(scalar_order ((min_le_right _ _).trans (min_le_left _ _))).trans (lo _),
        (up _).trans (scalar_order ((le_max_left _ _).trans (le_max_right _ _)))⟩
    split
    · have h := reciprocal_bounds ha hb (lo (boundaryHeight w)) (up _)
      exact ⟨(scalar_order ((min_le_right _ _).trans (min_le_right _ _))).trans h.1,
        h.2.trans (scalar_order ((le_max_right _ _).trans (le_max_right _ _)))⟩
    exact ⟨(scalar_order (min_le_left _ _)).trans_eq (one_smul _ _),
      (one_smul (ℝ) (1 : Space d)).symm.trans_le (scalar_order (le_max_left _ _))⟩
  exact ⟨((edge_measurable hm hp).comp (fourier 1).continuous.measurable).aestronglyMeasurable,
    by positivity,Eventually.of_forall fun t => (hx (fourier 1 t)).1,
    Eventually.of_forall fun t => (hx (fourier 1 t)).2⟩

theorem strip_from_line (hm : Measurable P) (ha : 0 < a) (hb : 0 < b)
    (lo : ∀ u, a • (1 : Space d) ≤ P u) (up : ∀ u, P u ≤ b • (1 : Space d)) :
    ∃ G H, StripPair (circleData P) G H (min 1 (min a b⁻¹)) (max 1 (max b a⁻¹)) ∧
      (∀ u : ℝ, edgeField P (stripCoordinate (1 + Complex.I * u)) = P u) ∧
      (∀ u : ℝ, edgeField P (stripCoordinate (-1 + Complex.I * u)) = (P u)⁻¹) := by
  obtain ⟨G,H,h⟩ := symmetric_strip (edge_weight hm ha hb lo up)
    (edge_mirror fun u => fiber_pos ha (lo u))
  exact ⟨G,H,h,edge_right P,edge_left P⟩

end LieMemory
