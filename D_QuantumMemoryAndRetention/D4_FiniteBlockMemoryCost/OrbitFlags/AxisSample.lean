import SampleChoice
import RotationGeometry

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Metric BlockDiagMemory
open scoped Matrix.Norms.Frobenius ComplexOrder

theorem axis_sample {d e : ℕ} (S : Coordinates (2*e) → ℂ → Space d)
    {ρ : Space d} (hρ : IsFaithfulState ρ)
    (unit : ∀ x (t : ℝ), S x (Complex.I*t) ∈ unitaryGroup (Fin d) ℂ)
    (con : Continuous (boundaryMotion S).uncurry) (a : ℝ)
    {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (sep : SeparatedOn (rotated (boundaryMotion S) ρ) 0 δ c)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ ε ∧
    ∃ (u : ℕ) (N : ReadoutData d u) (A D q : ℝ),
      0 < D * (4*A/(c*q))^(2*e) ∧
      ∀ n m : ℕ, 0 < m →
        ∃ J : SampleRegion n m e (rotated (boundaryMotion S) ρ) 0 δ' A D q,
          ResolutionScale J N |a| c ∧ J.μ = centeredLaw (2*e) δ' ∧ 2*J.τ ≤ 1 ∧
          J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ)) ∧
          16 * kernelSize * J.τ * (((n-m:ℕ):ℝ)*a) ≤ 1 := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Space d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℂ))
  have hm : StronglyMeasurable (rotated (boundaryMotion S) ρ).uncurry :=
    ((con.mul (continuous_const (y := ρ))).mul con.star).stronglyMeasurable
  have st (t : ℝ) (x : Coordinates (2*e)) :
      IsQuantumState (rotated (boundaryMotion S) ρ t x) := by
    unfold rotated
    refine ⟨hρ.1.posSemidef.mul_mul_conjTranspose_same _, ?_⟩
    have hu : (boundaryMotion S t x)ᴴ * boundaryMotion S t x = 1 :=
      mem_unitaryGroup_iff'.mp (unit x t)
    rw [trace_mul_cycle, hu, Matrix.one_mul, hρ.2]
  have hδ : 0 < min δ ε := lt_min hd hp
  refine ⟨min δ ε, hδ, min_le_right _ _, sample_choice _ a hδ hc ?_ hm st⟩
  intro t ht ht' x hx y hy
  have hs := min_le_left δ ε
  exact sep t ht (ht'.trans hs) x (closedBall_subset_closedBall hs hx)
    y (closedBall_subset_closedBall hs hy)

end LieMemory
