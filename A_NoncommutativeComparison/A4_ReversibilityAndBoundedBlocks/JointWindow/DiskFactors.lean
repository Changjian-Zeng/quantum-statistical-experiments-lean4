import DiskMatrix
import DiskRadial
import BoundaryFactor

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
variable {d : ℕ} {a b c : ℝ} {W G H : BoundaryCircle → Space d}

def RadialRecovery (G : BoundaryCircle → Space d) : Prop :=
  ∀ i j, Tendsto (fun r : ℝ => ∫ t : BoundaryCircle,
    ‖diskMatrix G ((r:ℂ) * fourier 1 t) i j - G t i j‖^2 ∂circleLaw) (𝓝[<] 1) (𝓝 0)

theorem radial_recovery (hg : CircleAnalytic G)
    (hb : ∀ i j, ∀ᵐ t ∂circleLaw, ‖G t i j‖ ≤ c) : RadialRecovery G := by
  intro i j
  have hm : MemLp (fun t => G t i j) 2 circleLaw :=
    MemLp.of_bound (hg.1 i j).aestronglyMeasurable c (hb i j)
  exact (radial_boundary hm (hg.2 i j)).2

structure DiskPair (G H : BoundaryCircle → Space d) (a b : ℝ) : Prop where
  forward : AnalyticOnNhd ℂ (diskMatrix G) (Metric.ball 0 1)
  backward : AnalyticOnNhd ℂ (diskMatrix H) (Metric.ball 0 1)
  bounded : ∀ z : ℂ, ‖z‖ < 1 → ∀ i j, ‖diskMatrix G z i j‖ ≤ Real.sqrt |b|
  inverseBound : ∀ z : ℂ, ‖z‖ < 1 → ∀ i j, ‖diskMatrix H z i j‖ ≤ Real.sqrt a⁻¹
  unit : ∀ z : ℂ, ‖z‖ < 1 → diskMatrix G z * diskMatrix H z = 1 ∧
    diskMatrix H z * diskMatrix G z = 1
  limitG : RadialRecovery G
  limitH : RadialRecovery H

theorem disk_pair (hg : CircleAnalytic G) (hh : CircleAnalytic H)
    (bg : ∀ i j, ∀ᵐ t ∂circleLaw, ‖G t i j‖ ≤ Real.sqrt |b|)
    (bh : ∀ i j, ∀ᵐ t ∂circleLaw, ‖H t i j‖ ≤ Real.sqrt a⁻¹)
    (hu : ∀ᵐ t ∂circleLaw, G t * H t = 1 ∧ H t * G t = 1) :
    DiskPair G H a b := by
  exact ⟨diskMatrix_analytic hg.1,diskMatrix_analytic hh.1,
    fun _ hz => diskMatrix_bound hg.1 bg hg.2 hz,
    fun _ hz => diskMatrix_bound hh.1 bh hh.2 hz,
    fun z hz => ⟨diskMatrix_mul hg.1 hh.1 bg bh hg.2 hh.2 (hu.mono fun _ ht => ht.1) z hz,
      diskMatrix_mul hh.1 hg.1 bh bg hh.2 hg.2 (hu.mono fun _ ht => ht.2) z hz⟩,
    radial_recovery hg bg,radial_recovery hh bh⟩

theorem right_disk_factor (h : CircleWeight W a b) :
    ∃ G H, CircleFactor W G H a b ∧ DiskPair G H a b := by
  obtain ⟨G,H,u⟩ := circle_factor h
  exact ⟨G,H,u,disk_pair u.forward u.backward u.bounded u.inverseBound u.unit⟩

theorem left_disk_factor (h : CircleWeight W a b) :
    ∃ G H, DiskPair G H a b ∧
      (∀ᵐ t ∂circleLaw, G t * H t = 1 ∧ H t * G t = 1 ∧ G t * (G t)ᴴ = W t) := by
  obtain ⟨G,H,hg,hh,bg,bh,hu⟩ := left_circle_factor h
  exact ⟨G,H,disk_pair hg hh bg bh (hu.mono fun _ ht => ⟨ht.1,ht.2.1⟩),hu⟩

end LieMemory
