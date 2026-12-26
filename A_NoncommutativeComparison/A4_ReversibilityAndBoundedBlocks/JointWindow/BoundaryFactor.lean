import WeightedGram
import BoundaryBounds

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {a b : ℝ} {W : BoundaryCircle → Space d}

structure CircleFactor (W G H : BoundaryCircle → Space d) (a b : ℝ) : Prop where
  forward : CircleAnalytic G
  backward : CircleAnalytic H
  bounded : ∀ i j, ∀ᵐ t ∂circleLaw, ‖G t i j‖ ≤ Real.sqrt |b|
  inverseBound : ∀ i j, ∀ᵐ t ∂circleLaw, ‖H t i j‖ ≤ Real.sqrt a⁻¹
  unit : ∀ᵐ t ∂circleLaw, G t * H t = 1 ∧ H t * G t = 1
  weight : ∀ᵐ t ∂circleLaw, (G t)ᴴ * G t = W t

theorem circle_factor (h : CircleWeight W a b) :
    ∃ G H, CircleFactor W G H a b := by
  obtain ⟨R,M,hr,hd,_,hm,hg⟩ := gram_construction h
  obtain ⟨P,Q,hp,hq,hs,hi,hj⟩ := boundary_roots hm
  let G := fun t => Q * ((R t)ᴴ * W t)
  let H := fun t => R t * Q
  have he : ∀ᵐ t ∂circleLaw, G t * H t = 1 ∧ H t * G t = 1 ∧ (G t)ᴴ * G t = W t := by
    filter_upwards [hg,h.pos] with t ht hw
    exact boundary_pair hp hq hs hi hj hw.isHermitian ht
  have hb : ∀ᵐ t ∂circleLaw, ∀ i j, ‖G t i j‖ ≤ Real.sqrt |b| ∧
      ‖H t i j‖ ≤ Real.sqrt a⁻¹ := by
    filter_upwards [he,h.lower,h.upper] with t hz hl hu
    exact boundary_norms h.positive hl hu hz.1 hz.2.2
  exact ⟨G,H,fourier_matrix_left Q _ hd.1 hd.2,fourier_matrix_right Q R hr.1 hr.2,
    fun i j => hb.mono fun _ ht => (ht i j).1,fun i j => hb.mono fun _ ht => (ht i j).2,
    he.mono fun _ ht => ⟨ht.1,ht.2.1⟩,he.mono fun _ ht => ht.2.2⟩

theorem CircleWeight.transpose (h : CircleWeight W a b) :
    CircleWeight (fun t => (W t)ᵀ) a b := by
  have mono {X Y : Space d} (hxy : X ≤ Y) : Xᵀ ≤ Yᵀ := by
    rw [← sub_nonneg,nonneg_iff_posSemidef,← transpose_sub]
    exact (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hxy)).transpose
  refine ⟨?_,h.positive,?_,?_⟩
  · have hc : Continuous (fun M : Space d => Mᵀ) := by fun_prop
    exact hc.comp_aestronglyMeasurable h.measurable
  · filter_upwards [h.lower] with t ht
    simpa only [transpose_smul,transpose_one] using mono ht
  filter_upwards [h.upper] with t ht
  simpa only [transpose_smul,transpose_one] using mono ht

theorem left_circle_factor (h : CircleWeight W a b) :
    ∃ G H, CircleAnalytic G ∧ CircleAnalytic H ∧
      (∀ i j, ∀ᵐ t ∂circleLaw, ‖G t i j‖ ≤ Real.sqrt |b|) ∧
      (∀ i j, ∀ᵐ t ∂circleLaw, ‖H t i j‖ ≤ Real.sqrt a⁻¹) ∧
      (∀ᵐ t ∂circleLaw, G t * H t = 1 ∧ H t * G t = 1 ∧ G t * (G t)ᴴ = W t) := by
  obtain ⟨G,H,u⟩ := circle_factor h.transpose
  refine ⟨fun t => (G t)ᵀ,fun t => (H t)ᵀ,
    ⟨fun i j => u.forward.1 j i,fun i j => u.forward.2 j i⟩,
    ⟨fun i j => u.backward.1 j i,fun i j => u.backward.2 j i⟩,
    fun i j => u.bounded j i,fun i j => u.inverseBound j i,?_⟩
  filter_upwards [u.unit,u.weight] with t hu hw
  have eq : ((G t)ᵀ)ᴴ = ((G t)ᴴ)ᵀ := rfl
  rw [eq,← transpose_mul,← transpose_mul,← transpose_mul,hu.1,hu.2,hw,
    transpose_one,transpose_transpose]
  exact ⟨rfl,rfl,rfl⟩

end LieMemory
