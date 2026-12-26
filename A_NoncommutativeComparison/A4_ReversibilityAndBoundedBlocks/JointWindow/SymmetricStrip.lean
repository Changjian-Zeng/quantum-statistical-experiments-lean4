import NormalizedPair
import StripCoordinate
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

variable {d : ℕ} {a b : ℝ} {W G H : BoundaryCircle → Space d}

def stripMatrix (G : BoundaryCircle → Space d) (z : ℂ) : Space d :=
  diskMatrix G (stripCoordinate z)

theorem reflection_derivative {F T : ℂ → Space d}
    (hf : DifferentiableAt ℂ F 0) (ht : DifferentiableAt ℂ T 0)
    (f0 : F 0 = 1) (t0 : T 0 = 1)
    (hi : ∀ z : ℂ, |z.re| < 1 → F z * T z = 1)
    (hr : ∀ z, (T (-conj z))ᴴ = F z) : (deriv F 0).IsHermitian := by
  have h := complex_factor hf.hasDerivAt
  have k : HasDerivAt (fun t : ℝ => T (-t)) (-deriv T 0) 0 := by
    have e := ((hasDerivAt_id' (0:ℝ)).ofReal_comp).neg
    simpa only [Function.comp_def,Complex.ofReal_one,neg_smul,one_smul] using!
      ht.hasDerivAt.scomp_of_eq (0:ℝ) e (by simp)
  have k' : HasDerivAt (fun t : ℝ => F t) (star (-deriv T 0)) 0 := by
    refine k.star.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change F ↑t = (T (-↑t))ᴴ
    simpa only [Complex.conj_ofReal] using (hr ↑t).symm
  have l := hf.hasDerivAt.mul ht.hasDerivAt
  have m : HasDerivAt (fun _ : ℂ => (1 : Space d)) (deriv F 0 * T 0 + F 0 * deriv T 0) 0 := by
    apply l.congr_of_eventuallyEq
    have cl : Continuous (fun z : ℂ => |z.re|) := Complex.continuous_re.abs
    filter_upwards [cl.continuousAt.eventually (gt_mem_nhds (show |(0:ℂ).re| < 1 by simp))]
      with z hz
    exact (hi z hz).symm
  have e := m.unique (hasDerivAt_const (0:ℂ) (1 : Space d))
  rw [t0,f0,Matrix.mul_one,Matrix.one_mul,add_eq_zero_iff_eq_neg] at e
  have f := k'.unique h
  rw [← e,Matrix.star_eq_conjTranspose] at f
  exact f

structure StripPair (W G H : BoundaryCircle → Space d) (a b : ℝ) : Prop where
  transposed : CircleFactor (fun t => (W t)ᵀ) (fun t => (G t)ᵀ) (fun t => (H t)ᵀ) a b
  disk : DiskPair G H a b
  boundary : ∀ᵐ t ∂circleLaw, G t * H t = 1 ∧ H t * G t = 1 ∧ G t * (G t)ᴴ = W t
  forward : ∀ z : ℂ, |z.re| < 1 → AnalyticAt ℂ (stripMatrix G) z
  backward : ∀ z : ℂ, |z.re| < 1 → AnalyticAt ℂ (stripMatrix H) z
  unit : ∀ z : ℂ, |z.re| < 1 → stripMatrix G z * stripMatrix H z = 1 ∧
    stripMatrix H z * stripMatrix G z = 1
  bounded : ∀ z : ℂ, |z.re| < 1 → ∀ i j, ‖stripMatrix G z i j‖ ≤ Real.sqrt |b| ∧
    ‖stripMatrix H z i j‖ ≤ Real.sqrt a⁻¹
  origin : stripMatrix G 0 = 1 ∧ stripMatrix H 0 = 1
  reflection : ∀ z, (stripMatrix H (-conj z))ᴴ = stripMatrix G z
  axial : ∀ t : ℝ, stripMatrix G (Complex.I * t) ∈ Matrix.unitaryGroup (Fin d) ℂ
  hermitian : (deriv (stripMatrix G) 0).IsHermitian

theorem symmetric_strip (h : CircleWeight W a b) (hw : mirrorWeight W) :
    ∃ G H, StripPair W G H a b := by
  obtain ⟨G,H,u,p,eg,eh,hb,he⟩ := normalize_left h hw
  have hf (z : ℂ) (hz : |z.re| < 1) : AnalyticAt ℂ (stripMatrix G) z :=
    (p.forward _ (mem_ball_zero_iff.mpr (stripCoordinate_norm hz))).comp
      (stripCoordinate_analytic hz)
  have ht (z : ℂ) (hz : |z.re| < 1) : AnalyticAt ℂ (stripMatrix H) z :=
    (p.backward _ (mem_ball_zero_iff.mpr (stripCoordinate_norm hz))).comp
      (stripCoordinate_analytic hz)
  have hi (z : ℂ) (hz : |z.re| < 1) : stripMatrix G z * stripMatrix H z = 1 ∧
      stripMatrix H z * stripMatrix G z = 1 := p.unit _ (stripCoordinate_norm hz)
  have hr (z : ℂ) : (stripMatrix H (-conj z))ᴴ = stripMatrix G z := by
    have hm : stripCoordinate (-conj z) = -conj (stripCoordinate z) := mirror_strip z
    rw [stripMatrix,stripMatrix,hm,he]
  have gf : stripMatrix G 0 = 1 := by rw [stripMatrix,stripCoordinate_zero,eg]
  have gh : stripMatrix H 0 = 1 := by rw [stripMatrix,stripCoordinate_zero,eh]
  refine ⟨G,H,u,p,hb,hf,ht,hi,fun z hz i j =>
    ⟨p.bounded _ (stripCoordinate_norm hz) i j,p.inverseBound _ (stripCoordinate_norm hz) i j⟩,
    ⟨gf,gh⟩,hr,?_,reflection_derivative (hf 0 (by simp)).differentiableAt
    (ht 0 (by simp)).differentiableAt gf gh (fun z hz => (hi z hz).1) hr⟩
  intro t
  have e : -conj (Complex.I * t) = Complex.I * t := by simp
  have hx := hr (Complex.I * t)
  rw [e] at hx
  have hy := congrArg Matrix.conjTranspose hx
  rw [conjTranspose_conjTranspose] at hy
  have hu := hi (Complex.I * t) (by simp)
  apply Unitary.mem_iff.mpr
  rw [Matrix.star_eq_conjTranspose,← hy]
  exact ⟨hu.2,hu.1⟩

end LieMemory
