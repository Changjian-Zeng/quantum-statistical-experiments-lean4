import QuantumSpectral.SphereMove
import QuantumSpectral.SphereMoveHull

/-! A single second moment with constant values on the matrix sphere. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality

variable {m : ℕ}

open scoped Matrix.Norms.Frobenius in
private theorem sphere_compact (m : ℕ) : IsCompact {X : Space m | sq X = 1} := by
  have he : {X : Space m | sq X = 1} = Metric.sphere (0 : Space m) 1 := by
    ext X
    rw [mem_ofPred_eq, frobenius_square, Metric.mem_sphere, dist_zero_right]
    simpa using sq_eq_sq₀ (norm_nonneg X) (zero_le_one' ℝ)
  rw [he]
  exact isCompact_sphere _ _

private def moment (n : ℕ) (X : Space m) :=
  vecMulVec (flat (matTensorPow X n)) (star (flat (matTensorPow X n)))

private theorem moment_pair (X Y : Space m) (n : ℕ) :
    ((moment n X)ᴴ * moment n Y).trace =
      (Xᴴ * Y).trace ^ n * (Yᴴ * X).trace ^ n := by
  unfold moment
  rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (flat (matTensorPow X n)),
    flat_dot, flat_dot, sphere_word, sphere_word]

theorem sphere_mean (n : ℕ) (hne : ∃ X : Space m, sq X = 1) :
    ∃ P : Mat (Fin (m^n) × Fin (m^n)),
      P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) ''
        ((fun X : Space m => matTensorPow X n) '' {X | sq X = 1})) ∧
      ∀ X : Space m, sq X = 1 →
        (star (flat (matTensorPow X n)) ⬝ᵥ P *ᵥ flat (matTensorPow X n)).re = sq P := by
  let S := {X : Space m | sq X = 1}
  have hc : Continuous (moment (m := m) n) := by
    have hw : Continuous (fun Z : Space m => matTensorPow Z n) := word_continuous n
    apply continuous_matrix
    intro i j
    change Continuous fun Z : Space m =>
      matTensorPow Z n i.1 i.2 * star (matTensorPow Z n j.1 j.2)
    fun_prop
  have hm (X : Space m) (hx : X ∈ S) (Y : Space m) (hy : Y ∈ S) :
      ∃ U : Space m → Space m, U X = Y ∧ MapsTo U S S ∧
        ∀ A B, ((moment n A)ᴴ * moment n B).trace.re =
          ((moment n (U A))ᴴ * moment n (U B)).trace.re := by
    obtain ⟨U, e, h⟩ := sphere_move (show sq X = sq Y from
      (show sq X = 1 from hx).trans (show sq Y = 1 from hy).symm)
    refine ⟨U,e,?_,fun A B => ?_⟩
    · intro Z hz
      change sq (U Z) = 1
      rw [sq, h]
      exact hz
    · rw [moment_pair, moment_pair, h, h]
  obtain ⟨P,hp,he⟩ := sphere_hull (S := S) (A := moment n) hne ((sphere_compact m).image hc) hm
  refine ⟨P, ?_, fun X hx => ?_⟩
  · rw [image_image]
    exact hp
  · have h := he X hx
    unfold moment at h
    rw [conjTranspose_vecMulVec, star_star, trace_mul_comm, mul_vecMulVec,
      trace_vecMulVec, dotProduct_comm] at h
    exact h

end QuantumSpectral
