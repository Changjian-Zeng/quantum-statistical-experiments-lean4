import OddIntegral
import EdgeRecovery

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter Complex
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

theorem right_height_injective {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (pz : 0 < z.re) (pw : 0 < w.re) (he : boundaryHeight z = boundaryHeight w) :
    z = w := by
  have unit (v : ℂ) (h : ‖v‖ = 1) : v.re ^ 2 + v.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  have pos (v : ℂ) (hv : ‖v‖ = 1) (pv : 0 < v.re) :
      0 < 1 + v.im ∧ 0 < 1 - v.im := by
    constructor <;> nlinarith [unit v hv, sq_pos_of_pos pv]
  obtain ⟨hz₁, hz₂⟩ := pos z hz pz
  obtain ⟨hw₁, hw₂⟩ := pos w hw pw
  rw [boundaryHeight, boundaryHeight, div_left_inj₀ Real.pi_ne_zero] at he
  have h := Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos hz₁ hz₂))
    (Set.mem_Ioi.mpr (div_pos hw₁ hw₂)) he
  rw [div_eq_div_iff hz₂.ne' hw₂.ne'] at h
  have hi : z.im = w.im := by nlinarith
  apply Complex.ext _ hi
  apply (sq_eq_sq₀ pz.le pw.le).mp
  rw [eq_sub_iff_add_eq.mpr (unit z hz), hi]
  exact (eq_sub_iff_add_eq.mpr (unit w hw)).symm

theorem arcInverse_character (u : ℝ) :
    fourier 1 ((arcInverse u : ℝ) : BoundaryCircle) = stripCoordinate (1 + I * u) := by
  refine right_height_injective (circle_first_norm _) (stripCoordinate_right u)
    (arc_character_pos (arcInverse_mem u)) (strip_height u).1 ?_
  exact (rightArc_inverse u).trans (strip_height u).2.symm

theorem arcInverse_ae {p : BoundaryCircle → Prop} (h : ∀ᵐ t ∂circleLaw, p t) :
    ∀ᵐ u : ℝ ∂volume, p ((arcInverse u : ℝ) : BoundaryCircle) := by
  filter_upwards [height_ae_all h] with u hu
  exact hu _ (rightArc_inverse u)

def edgeForward (S : LineData d) (u : ℝ) : Space d :=
  S.forward ((arcInverse u : ℝ) : BoundaryCircle)

def edgeBackward (S : LineData d) (u : ℝ) : Space d :=
  S.backward ((arcInverse u : ℝ) : BoundaryCircle)

theorem edge_traces (S : LineData d) :
    ∀ᵐ u : ℝ ∂volume,
      StripLimit (stripMatrix S.forward) (1 + I * u) (edgeForward S u) ∧
      StripLimit (stripMatrix S.backward) (1 + I * u) (edgeBackward S u) ∧
      edgeForward S u * edgeBackward S u = 1 ∧ edgeBackward S u * edgeForward S u = 1 ∧
      edgeForward S u * (edgeForward S u)ᴴ = S.P u := by
  have hg : CircleAnalytic S.forward :=
    ⟨fun i j => S.pair.transposed.forward.1 j i, fun i j => S.pair.transposed.forward.2 j i⟩
  have hh : CircleAnalytic S.backward :=
    ⟨fun i j => S.pair.transposed.backward.1 j i, fun i j => S.pair.transposed.backward.2 j i⟩
  filter_upwards [arcInverse_ae (disk_matrix_boundary hg),
    arcInverse_ae (disk_matrix_boundary hh), arcInverse_ae S.pair.boundary]
    with u hu hv he
  obtain ⟨h₁, h₂, h₃⟩ := he
  rw [circleData, arcInverse_character, edge_right] at h₃
  rw [arcInverse_character] at hu hv
  exact ⟨strip_limit_of_disk (by simp) hu, strip_limit_of_disk (by simp) hv, h₁, h₂, h₃⟩

end LieMemory
