import ExpLine
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator ENNReal

variable {d : ℕ} {Y : ℝ → Space d} {B : ℝ}

theorem LineData.backward_mirror (S : LineData d) :
    ∀ᵐ t ∂circleLaw, S.backward (mirrorPoint t) = (S.forward t)ᴴ := by
  have w := edge_weight S.hm S.ha S.hb S.lo S.up
  have m := edge_mirror (P := S.P) fun u => fiber_pos S.ha (S.lo u)
  obtain ⟨J,K,v,_,ej,_,hk,_⟩ := normalize_right w.transpose m.transpose
  have eg : diskMatrix (fun t => (S.forward t)ᵀ) 0 = 1 := by
    have e := S.pair.origin.1
    rw [stripMatrix,stripCoordinate_zero] at e
    change (diskMatrix S.forward 0)ᵀ = 1
    rw [e,transpose_one]
  have eq := (unique_centered S.pair.transposed v eg ej).1
  have inv : ∀ᵐ t ∂circleLaw, K t = (S.backward t)ᵀ := by
    filter_upwards [eq,v.unit,S.pair.transposed.unit] with t ht a b
    exact (Matrix.right_inv_eq_left_inv
      (show J t * (S.backward t)ᵀ = 1 by rw [ht]; exact b.1) a.2).symm
  filter_upwards [eq,hk,mirror_preserving.quasiMeasurePreserving.ae inv] with t he hr hi
  rw [reflectedField,hi,he] at hr
  apply Matrix.transpose_injective
  change (S.backward (mirrorPoint t))ᵀ = ((S.forward t)ᵀ)ᴴ
  rw [← hr,conjTranspose_conjTranspose]

def oddField (S : LineData d) (Y : ℝ → Space d) (t : BoundaryCircle) : Space d :=
  S.backward t * signedData Y t * (S.backward t)ᴴ

theorem signedData_mirror (Y : ℝ → Space d) (t : BoundaryCircle) :
    signedData Y (mirrorPoint t) = -signedData Y t := by
  have ht (z : ℂ) : boundaryHeight (-conj z) = boundaryHeight z := by
    simp [boundaryHeight]
  rw [signedData,signedData,mirror_character,ht,Complex.neg_re,Complex.conj_re]
  rcases lt_trichotomy 0 (fourier 1 t).re with h | h | h
  · rw [ite_eq_right (by linarith),ite_eq_left (by linarith),ite_eq_left h]
  · rw [← h]
    simp
  · rw [ite_eq_left (by linarith),ite_eq_right (by linarith),ite_eq_left h,neg_neg]

theorem oddField_mirror (S : LineData d) (h : ∀ u, Y u = 0 ∨ S.P u = 1) :
    ∀ᵐ t ∂circleLaw, oddField S Y (mirrorPoint t) = -oddField S Y t := by
  filter_upwards [S.backward_mirror,S.pair.boundary] with t hr hv
  rw [oddField,oddField,signedData_mirror,hr]
  rcases h (boundaryHeight (fourier 1 t)) with hz | hu
  · have he : signedData Y t = 0 := by rw [signedData,hz]; simp
    simp [he]
  · have he : circleData S.P t = 1 := by rw [circleData,edgeField,hu]; simp
    have e : (S.forward t)ᴴ = S.backward t :=
      Matrix.right_inv_eq_left_inv (hv.2.2.trans he) hv.2.1
    rw [e,Matrix.mul_neg,Matrix.neg_mul]

theorem LineData.backward_memLp (S : LineData d) :
    MemLp S.backward ∞ circleLaw := by
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have h : MemLp (fun t => fun i j => S.backward t i j) ∞ circleLaw := by
    apply memLp_pi_iff.mpr
    intro i
    apply memLp_pi_iff.mpr
    intro j
    exact MemLp.of_bound (S.pair.transposed.backward.1 j i).aestronglyMeasurable _
      (S.pair.transposed.inverseBound j i)
  exact h.continuousLinearMap_comp M

theorem oddField_memLp (S : LineData d) (hm : Measurable Y) (hb : ∀ u, ‖Y u‖ ≤ B) :
    MemLp (oddField S Y) ∞ circleLaw := by
  have h := S.backward_memLp
  have q : MemLp (S.backward * signedData Y) ∞ circleLaw := h.mul (signedData_memLp hm hb)
  exact q.mul h.star

theorem oddField_integrable (S : LineData d) (hm : Measurable Y) (hb : ∀ u, ‖Y u‖ ≤ B) :
    Integrable (oddField S Y) circleLaw :=
  (oddField_memLp S hm hb).integrable le_top

end LieMemory
