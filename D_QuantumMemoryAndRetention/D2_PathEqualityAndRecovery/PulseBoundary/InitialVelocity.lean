import Extension
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
noncomputable section
namespace LieMemory
open Matrix Module NormedSpace
open scoped Matrix.Norms.Frobenius
variable {p d : ℕ} {σ : Space d} {x₀ : Coordinates p}

def realAdjoint (d : ℕ) : Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := conjTranspose_add
    map_smul' := by intro r x; rw [conjTranspose_smul,star_trivial,RingHom.id_apply] }

def timesI (d : ℕ) : Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun x := Complex.I • x
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := by intro r x; rw [smul_comm Complex.I r,RingHom.id_apply] }

def rotated (U : ℝ → Coordinates p → Space d) (σ : Space d) (t : ℝ) (x : Coordinates p) :=
  U t x * σ * (U t x)ᴴ

theorem rotation_velocity {U : ℝ → Space d} {L : Space d} (σ : Space d)
    (init : U 0 = 1) (du : HasDerivAt U (Complex.I • L) 0) (herm : L.IsHermitian) :
    HasDerivAt (fun t => U t * σ * (U t)ᴴ) (action L σ) 0 := by
  have adj : HasDerivAt (fun t => (U t)ᴴ) (Complex.I • L)ᴴ 0 :=
    (realAdjoint d).hasFDerivAt.comp_hasDerivAt 0 du
  have h := (du.mul_const σ).mul adj
  rw [init,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,conjTranspose_smul,
    herm.eq,Complex.star_def,Complex.conj_I,neg_smul,Matrix.mul_neg,Matrix.smul_mul,
    Matrix.mul_smul,← sub_eq_add_neg,← smul_sub] at h
  exact h

theorem initial_tangent {L : Coordinates p → Space d} {Y : Fin p → Space d}
    (σ : Space d) (dL : HasFDerivAt L (tangent Y) x₀) :
    HasFDerivAt (fun x => action (L x) σ) (tangent (fun j => action (Y j) σ)) x₀ := by
  let C := (-action σ).toContinuousLinearMap
  have e : (fun x => action (L x) σ) = C ∘ L := funext fun _ => swap_action _ _
  have eq : tangent (fun j => action (Y j) σ) = C.comp (tangent Y) := by
    apply ContinuousLinearMap.ext
    intro x
    change ∑ i, x i • action (Y i) σ = C (∑ i, x i • Y i)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,swap_action]
    rfl
  rw [e,eq]
  exact C.hasFDerivAt.comp x₀ dL

theorem path_regular {U : ℝ → Coordinates p → Space d} {L : Coordinates p → Space d}
    {Y : Fin p → Space d} (σ : Space d)
    (smooth : ContDiffAt ℝ 2 U.uncurry (0,x₀)) (init : ∀ x, U 0 x = 1)
    (du : ∀ x, HasDerivAt (fun t => U t x) (Complex.I • L x) 0)
    (herm : ∀ x, (L x).IsHermitian) (dL : HasFDerivAt L (tangent Y) x₀) :
    ContDiffAt ℝ 1 (increment (rotated U σ)).uncurry (0,x₀) ∧
    RegularAt (increment (rotated U σ)) x₀ (tangent (fun j => action (Y j) σ)) ∧
    movingPoint σ (increment (rotated U σ)) = rotated U σ := by
  have orbit : ContDiffAt ℝ 2 (rotated U σ).uncurry (0,x₀) :=
    (smooth.mul (contDiffAt_const (c := σ))).mul
      ((realAdjoint d).contDiff.contDiffAt.comp _ smooth)
  have c := increment_smooth orbit
  refine ⟨c,regular_of_smooth c ?_,moving_increment σ (fun x => ?_)⟩
  · have eq : increment (rotated U σ) 0 = fun x => action (L x) σ := by
      funext x
      simp only [increment,ite_true]
      exact (rotation_velocity σ (init x) (du x) (herm x)).deriv
    rw [eq]
    exact initial_tangent σ dL
  · simp [rotated,init]

def affineMotion (H : Space d) (Y : Fin p → Space d) (x : Coordinates p) := H + tangent Y x

def exponentialMotion (H : Space d) (Y : Fin p → Space d) (t : ℝ) (x : Coordinates p) :=
  exp (t • (Complex.I • affineMotion H Y x))

theorem affine_hermitian {H : Space d} {Y : Fin p → Space d}
    (hH : H.IsHermitian) (hy : ∀ i, (Y i).IsHermitian) (x : Coordinates p) :
    (affineMotion H Y x).IsHermitian := by
  apply (hermitianPart d).add_mem hH
  change ∑ i, x i • Y i ∈ hermitianPart d
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hy i)

theorem exponential_smooth (H : Space d) (Y : Fin p → Space d) :
    ContDiff ℝ 2 (exponentialMotion H Y).uncurry := by
  have ht : ContDiff ℝ 2 (fun z : ℝ × Coordinates p =>
      z.1 • timesI d (H + tangent Y z.2)) := by fun_prop
  have he : ContDiff ℝ 2 (exp : Space d → Space d) :=
    (show AnalyticOnNhd ℝ exp (Set.univ : Set (Space d))
      from fun x _ => exp_analytic (𝕂 := ℝ) x).contDiff
  exact he.comp ht

theorem exponential_regular {H : Space d} {Y : Fin p → Space d}
    (hH : H.IsHermitian) (hy : ∀ i, (Y i).IsHermitian) (σ : Space d) (x₀ : Coordinates p) :
    let g := rotated (exponentialMotion H Y) σ
    ContDiffAt ℝ 1 (increment g).uncurry (0,x₀) ∧
    RegularAt (increment g) x₀ (tangent (fun j => action (Y j) σ)) ∧
    movingPoint σ (increment g) = g := by
  apply path_regular (L := affineMotion H Y) σ (exponential_smooth H Y).contDiffAt
    (fun x => by simp [exponentialMotion]) _ (affine_hermitian hH hy)
  · exact (tangent Y).hasFDerivAt.const_add H
  intro x
  simpa only [zero_smul,exp_zero,Matrix.one_mul] using!
    (hasDerivAt_exp_smul_const (Complex.I • affineMotion H Y x) (0 : ℝ))

def boundaryMotion (B : Coordinates p → ℂ → Space d) (t : ℝ) (x : Coordinates p) :=
  B x (Complex.I * t)

theorem imaginary_velocity {B : ℂ → Space d} {L : Space d}
    (db : HasDerivAt B L 0) :
    HasDerivAt (fun t : ℝ => B (Complex.I * t)) (Complex.I • L) 0 := by
  have axis : HasDerivAt (fun t : ℝ => Complex.I * t) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
  exact db.scomp_of_eq (0 : ℝ) axis (by simp)

theorem boundary_regular {B : Coordinates p → ℂ → Space d} {L : Coordinates p → Space d}
    {Y : Fin p → Space d} (σ : Space d)
    (smooth : ContDiffAt ℝ 2 (boundaryMotion B).uncurry (0,x₀)) (init : ∀ x, B x 0 = 1)
    (db : ∀ x, HasDerivAt (B x) (L x) 0)
    (herm : ∀ x, (L x).IsHermitian) (dL : HasFDerivAt L (tangent Y) x₀) :
    let g := rotated (boundaryMotion B) σ
    ContDiffAt ℝ 1 (increment g).uncurry (0,x₀) ∧
    RegularAt (increment g) x₀ (tangent (fun j => action (Y j) σ)) ∧
    movingPoint σ (increment g) = g :=
  path_regular σ smooth (fun x => by simp [boundaryMotion,init])
    (fun x => imaginary_velocity (db x)) herm dL

end LieMemory
