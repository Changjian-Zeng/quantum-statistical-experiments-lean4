import InteriorRank
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace LieMemory
open Module Metric Filter Topology MeasureTheory
variable {p : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Fin p → ℝ → F} {Ω : Set ℝ} {x : Fin p → ℝ}

variable [FiniteDimensional ℝ F] {y : Fin p → ℝ}

def impulse (B : ∀ i, ContDiffBump (y i)) (w : ℝ → ℝ)
    (G : Fin p → Coordinates p → ℝ → F) (v : Coordinates p) (i : Fin p) :=
  ∫ u, B i u • (w u • G i v u)

omit [FiniteDimensional ℝ F] in
theorem impulse_continuous (B : ∀ i, ContDiffBump (y i)) {w : ℝ → ℝ}
    (hw : Continuous w) {G : Fin p → Coordinates p → ℝ → F}
    (hg : ∀ i, Continuous (G i).uncurry) (i : Fin p) :
    Continuous (fun v => impulse B w G v i) := by
  let q := fun v u => B i u • (w u • G i v u)
  have c : Continuous q.uncurry :=
    ((B i).continuous.comp continuous_snd).smul
      ((hw.comp continuous_snd).smul (hg i))
  have e (v) : impulse B w G v i = ∫ u in tsupport (B i), q v u := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro u hu
    have z : B i u = 0 := by
      by_contra ne
      exact hu (subset_closure (show u ∈ Function.support (B i) from ne))
    simp [z]
  simp only [e]
  exact continuous_parametric_integral_of_continuous c (B i).hasCompactSupport

omit [FiniteDimensional ℝ F] in
theorem impulse_derivative (B : ∀ i, ContDiffBump (y i)) {w : ℝ → ℝ}
    (hw : Continuous w) {G : Fin p → Coordinates p → ℝ → F}
    (hg : ∀ i, Continuous (G i).uncurry) {f : Coordinates p → F}
    (dv : ∀ᶠ v in 𝓝 (0:Coordinates p), HasFDerivAt f (tangent (impulse B w G v)) v) :
    ContDiffAt ℝ 1 f 0 ∧ ∀ i, HasDerivWithinAt
      (fun s : ℝ => f (s • Pi.single i 1)) (impulse B w G 0 i) (Set.Ioi 0) 0 := by
  have reg : Continuous (fun v => tangent (impulse B w G v)) := by
    apply continuous_clm_apply.mpr
    intro u
    change Continuous (fun v => ∑ i, u i • impulse B w G v i)
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.smul (impulse_continuous B hw hg i)
  constructor
  · exact contDiffAt_one_iff.mpr ⟨_,_,dv,reg.continuousOn,fun _ h => h⟩
  intro i
  let z : Coordinates p := Pi.single i 1
  have hz : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
  have k := dv.self_of_nhds.comp_hasDerivAt_of_eq 0 hz (zero_smul _ _).symm
  have eq : tangent (impulse B w G 0) z = impulse B w G 0 i := by
    change (∑ j, z j • impulse B w G 0 j) = _
    simp [z, Pi.single_apply]
  rw [eq] at k
  exact k.hasDerivWithinAt

end LieMemory
