import GaussianFrame
import SplitPure
import RayCompact
import RayContact
import FrameHull

noncomputable section
namespace NearForms
open Matrix QCert CongruentForms CircleLimits SphereMoments MeasureTheory RayForms
set_option maxHeartbeats 1800000

theorem finite_word_frame (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (t : J → ℝ) (x : J → D → ℂ),
      (∀ i, 0 ≤ t i) ∧ (∀ i, (∑ k, ‖x i k‖^2) = 1) ∧
      (∑ i, t i • RayForms.effect (wordVector (x i) n)) =
        symColumn D n * (symColumn D n)ᴴ ∧
      (∑ i, t i) = sizeAt D n := by
  let _ := directions_prob D
  let F := fun (z : D → ℂ) (p : (Fin n → D) × (Fin n → D)) => wordPair p.1 p.2 z
  have fc : Continuous F := continuous_pi fun p => word_pair_continuous p.1 p.2
  have fi : Integrable F (directions D) :=
    Integrable.of_eval fun p => word_pair_integrable p.1 p.2
  have ae : ∀ᵐ z ∂directions D, z ∈ {z : D → ℂ | (∑ k, ‖z k‖^2) = 1} := by
    refine (directions_unit D).mono fun z h => ?_
    rw [contact_dot] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  obtain ⟨J, inst, w, x, pos, unit, tot, mass⟩ :=
    finite_integral ((sphere_compact D).image fc) ae fi
  have sz : 0 ≤ sizeAt D n := Nat.cast_nonneg _
  refine ⟨J, inst, fun i => sizeAt D n * w i, x,
    fun i => mul_nonneg sz (pos i).le, unit, ?_, ?_⟩
  · ext a b : 1
    have e := congrFun tot (a,b)
    rw [eval_integral (f := F) fi.eval] at e
    simp only [Finset.sum_apply, Pi.smul_apply, F, Complex.real_smul] at e
    rw [← gaussian_frame a b, ← e, Finset.mul_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    rfl
  · rw [← Finset.mul_sum, mass, mul_one]

theorem finite_frame (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (t : J → ℝ) (x : J → D → ℂ),
      (∀ i, 0 ≤ t i) ∧ (∀ i, (∑ k, ‖x i k‖^2) = 1) ∧
      (∑ i, t i • RayForms.effect (pureCoord n (x i))) = 1 ∧
      (∑ i, t i) = (Fintype.card ↥(typeSet D n) : ℝ) := by
  obtain ⟨J, inst, t, x, pos, unit, eq, mass⟩ := finite_word_frame D n
  refine ⟨J, inst, t, x, pos, unit, ?_, mass⟩
  have e := congrArg (fun A => (symColumn D n)ᴴ * A * symColumn D n) eq
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, effect_pull] at e
  simp only [Matrix.mul_assoc, sym_iso, Matrix.mul_one] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have id : wordVector (x i) n = symColumn D n *ᵥ pureCoord n (x i) :=
    (pure_expand (x i) n).symm
  rw [id, Matrix.mulVec_mulVec, sym_iso, Matrix.one_mulVec]

end NearForms
#print axioms NearForms.finite_word_frame
#print axioms NearForms.finite_frame
