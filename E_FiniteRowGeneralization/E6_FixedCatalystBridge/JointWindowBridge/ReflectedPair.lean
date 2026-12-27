import CircleReflection
import BoundaryUniqueness
import CenterUnitary
import DiskFactors

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ} {W G H J : BoundaryCircle → Space d}

def reflectedField (G : BoundaryCircle → Space d) (t : BoundaryCircle) :=
  (G (mirrorPoint t))ᴴ

def mirrorWeight (W : BoundaryCircle → Space d) : Prop :=
  ∀ᵐ t ∂circleLaw, W t * W (mirrorPoint t) = 1

theorem reflected_regular (h : BoundaryRegular G) : BoundaryRegular (reflectedField G) := by
  intro i j
  obtain ⟨hi,⟨b,hb⟩,hn⟩ := h j i
  let f := fun t => G t j i
  exact ⟨mirror_integrable (f := f) hi,⟨b,mirror_bound (f := f) hb⟩,mirror_no_negative (f := f) hn⟩

theorem reflected_series (G : BoundaryCircle → Space d) (z : ℂ) :
    diskMatrix (reflectedField G) z = (diskMatrix G (-conj z))ᴴ := by
  ext i j
  exact mirror_diskSeries (fun t => G t j i) z

theorem disk_zero_left (h : CircleAnalytic G) (U : Space d)
    (eq : ∀ᵐ t ∂circleLaw, J t = U * G t) :
    diskMatrix J 0 = U * diskMatrix G 0 := by
  ext i j
  simp only [diskMatrix,Matrix.of_apply,diskSeries_zero,Matrix.mul_apply]
  calc
    _ = ∫ t, ∑ k, U i k * G t k j ∂circleLaw := by
      apply integral_congr_ae
      filter_upwards [eq] with t ht
      rw [ht,Matrix.mul_apply]
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => (h.1 k j).const_mul (U i k))]
      simp only [integral_const_mul]

theorem disk_congr (he : ∀ᵐ t ∂circleLaw, J t = G t) (z : ℂ) :
    diskMatrix J z = diskMatrix G z := by
  ext i j
  have he' : (fun t => J t i j) =ᵐ[circleLaw] (fun t => G t i j) :=
    he.mono fun t ht => congrArg (fun M : Space d => M i j) ht
  simp only [diskMatrix,Matrix.of_apply,diskSeries,fourierCoeff_congr_ae he']

theorem CircleFactor.regular (u : CircleFactor W G H a b) :
    BoundaryRegular G ∧ BoundaryRegular H :=
  ⟨fun i j => ⟨u.forward.1 i j,⟨_,u.bounded i j⟩,u.forward.2 i j⟩,
    fun i j => ⟨u.backward.1 i j,⟨_,u.inverseBound i j⟩,u.backward.2 i j⟩⟩

theorem reflected_unitary (u : CircleFactor W G H a b) (hw : mirrorWeight W) :
    ∃ U : Space d, U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (diskMatrix H 0)ᴴ = U * diskMatrix G 0 ∧
      ∀ᵐ t ∂circleLaw, reflectedField H t = U * G t := by
  have eq : ∀ᵐ t ∂circleLaw, (G t)ᴴ * G t = (reflectedField H t)ᴴ * reflectedField H t := by
    filter_upwards [u.weight,hw,mirror_preserving.quasiMeasurePreserving.ae u.weight,
      mirror_preserving.quasiMeasurePreserving.ae u.unit] with t hg he ht hi
    unfold reflectedField
    rw [conjTranspose_conjTranspose,hg]
    have h : W (mirrorPoint t) * (H (mirrorPoint t) * (H (mirrorPoint t))ᴴ) = 1 := by
      rw [← ht,Matrix.mul_assoc,← Matrix.mul_assoc (G _),hi.1,Matrix.one_mul,
        ← conjTranspose_mul,hi.2,conjTranspose_one]
    exact left_inv_eq_right_inv he h
  have hi : ∀ᵐ t ∂circleLaw, reflectedField H t * reflectedField G t = 1 ∧
      reflectedField G t * reflectedField H t = 1 := by
    filter_upwards [mirror_preserving.quasiMeasurePreserving.ae u.unit] with t ht
    unfold reflectedField
    rw [← conjTranspose_mul,← conjTranspose_mul,ht.1,ht.2,conjTranspose_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨U,hu,hU⟩ := boundary_uniqueness u.regular.1 u.regular.2
    (reflected_regular u.regular.2) (reflected_regular u.regular.1) eq u.unit hi
  have hs := disk_zero_left u.forward U hU
  rw [reflected_series,map_zero,neg_zero] at hs
  exact ⟨U,hu,hs,hU⟩

end LieMemory
