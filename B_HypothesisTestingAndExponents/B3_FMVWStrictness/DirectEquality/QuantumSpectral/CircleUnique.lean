import QuantumSpectral.CircleMoments
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Analytic moments determine a probability measure on the unit circle.
The Laurent polynomial density argument follows the Stone-Weierstrass
construction for the additive circle in Mathlib.Analysis.Fourier.AddCircle. -/
noncomputable section
namespace QuantumSpectral
open MeasureTheory Set Algebra Submodule
open scoped ComplexConjugate

private def characterPower (n : ℤ) : C(Circle, ℂ) where
  toFun x := (↑(x^n : Circle) : ℂ)
  continuous_toFun := (show Continuous (fun x : Circle => (x : ℂ)) from
    continuous_subtype_val).comp (continuous_id.zpow n)

private theorem power_neg (n : ℤ) (x : Circle) :
    characterPower (-n) x = conj (characterPower n x) := by
  change (↑(x^(-n) : Circle) : ℂ) = conj (↑(x^n : Circle) : ℂ)
  rw [zpow_neg, Circle.coe_inv_eq_conj]

private def laurent : StarSubalgebra ℂ C(Circle, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range characterPower)
  star_mem' := by
    change Algebra.adjoin ℂ (range characterPower) ≤ star (Algebra.adjoin ℂ (range characterPower))
    apply Algebra.adjoin_le
    rintro _ ⟨n,rfl⟩
    exact Algebra.subset_adjoin ⟨-n,ContinuousMap.ext (power_neg n)⟩

private theorem dense_powers : Dense (span ℂ (range characterPower) : Set C(Circle, ℂ)) := by
  have sep : laurent.SeparatesPoints := by
    intro x y ne
    refine ⟨_,⟨characterPower 1,Algebra.subset_adjoin ⟨1,rfl⟩,rfl⟩,?_⟩
    change (↑(x^(1:ℤ) : Circle) : ℂ) ≠ (↑(y^(1:ℤ) : Circle) : ℂ)
    rw [zpow_one,zpow_one]
    exact fun h => ne (Circle.ext h)
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    laurent sep
  have eq : laurent.toSubalgebra.toSubmodule = span ℂ (range characterPower) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro f hf
    refine Submonoid.closure_induction (fun _ => id) ⟨0,?_⟩ ?_ hf
    · ext x
      change (↑(x^(0:ℤ) : Circle) : ℂ) = 1
      rw [zpow_zero,Circle.coe_one]
    · rintro _ _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      refine ⟨i+j,ContinuousMap.ext fun x => ?_⟩
      change (↑(x^(i+j) : Circle) : ℂ) =
        (↑(x^i : Circle) : ℂ) * (↑(x^j : Circle) : ℂ)
      rw [zpow_add, Circle.coe_mul]
  rw [← eq]
  intro f
  have mem : f ∈ laurent.topologicalClosure := by rw [dense]; exact trivial
  exact mem

private def momentFunctional (μ : ProbabilityMeasure Circle) :
    C(Circle, ℂ) →L[ℂ] ℂ := by
  let L : C(Circle, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x, f x ∂(μ : Measure Circle)
    map_add' := by
      intro f g
      exact integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := by
      intro c f
      exact integral_const_mul c f }
  refine L.mkContinuous 1 fun f => ?_
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure Circle)) (f := f)
    (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
  rw [probReal_univ,mul_one] at h
  rw [one_mul]
  exact h

theorem moments_unique {μ ν : ProbabilityMeasure Circle}
    (a : VanishingMoments μ) (b : VanishingMoments ν) : μ = ν := by
  have nat (n : ℕ) : (∫ x : Circle, (x:ℂ)^n ∂(μ : Measure Circle)) =
      ∫ x : Circle, (x:ℂ)^n ∂(ν : Measure Circle) := by
    rcases n with _ | n
    · simp
    · rw [a _ (Nat.succ_pos n), b _ (Nat.succ_pos n)]
  have eq : momentFunctional μ = momentFunctional ν := by
    refine ContinuousLinearMap.ext_on dense_powers ?_
    rintro _ ⟨n,rfl⟩
    change (∫ x, characterPower n x ∂(μ : Measure Circle)) =
      ∫ x, characterPower n x ∂(ν : Measure Circle)
    cases n with
    | ofNat k =>
      simpa only [characterPower,ContinuousMap.coe_mk, Int.ofNat_eq_natCast,
        zpow_natCast, Circle.coe_pow] using nat k
    | negSucc k =>
      rw [show Int.negSucc k = -((k+1:ℕ):ℤ) from rfl]
      simp_rw [power_neg]
      rw [integral_conj,integral_conj]
      simp only [characterPower, ContinuousMap.coe_mk, zpow_natCast, Circle.coe_pow, nat]
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Circle, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have agree : (∫ x, (f x : ℂ) ∂(μ : Measure Circle)) =
      ∫ x, (f x : ℂ) ∂(ν : Measure Circle) := congrArg (fun L : C(Circle, ℂ) →L[ℂ] ℂ => L g) eq
  rw [integral_complex_ofReal,integral_complex_ofReal] at agree
  exact Complex.ofReal_injective agree

end QuantumSpectral
