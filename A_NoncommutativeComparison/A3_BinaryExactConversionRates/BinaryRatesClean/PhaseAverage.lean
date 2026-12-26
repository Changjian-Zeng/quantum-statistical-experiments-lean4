import PhaseRoots
import RayBase

noncomputable section
namespace RayForms
open Matrix QCert CongruentForms
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem phase_coord (x : D → ℂ) (z : D → Fin (n+1)) (t : ↥(typeSet D n)) :
    pureCoord n (phaseVector x z) t = pureCoord n x t * phaseWord z t := by
  simp only [pureCoord,phaseVector,phaseWord,mul_pow,Finset.prod_mul_distrib,mul_assoc]

theorem phase_effect (x : D → ℂ) (z : D → Fin (n+1)) (t u : ↥(typeSet D n)) :
    effect (pureCoord n (phaseVector x z)) t u =
      effect (pureCoord n x) t u * (phaseWord z t * star (phaseWord z u)) := by
  change pureCoord n (phaseVector x z) t * star (pureCoord n (phaseVector x z) u) =
    (pureCoord n x t * star (pureCoord n x u)) * _
  rw [phase_coord,phase_coord,star_mul]
  ring

theorem phase_sum (x : D → ℂ) (n : ℕ) :
    (∑ z : D → Fin (n+1), effect (pureCoord n (phaseVector x z))) =
      (Fintype.card (D → Fin (n+1)) : ℝ) •
        diagonal (fun t => (Complex.normSq (pureCoord n x t) : ℂ)) := by
  ext t u : 1
  simp only [Matrix.sum_apply,phase_effect,← Finset.mul_sum,phase_orthogonal,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_natCast]
  by_cases e : t = u
  · subst u
    rw [ite_eq_left rfl,diagonal_apply_eq]
    change (pureCoord n x t * star (pureCoord n x t)) * _ = _
    rw [Complex.star_def,Complex.mul_conj,mul_comm]
  · rw [ite_eq_right e,diagonal_apply_ne _ e,mul_zero,mul_zero]

theorem phase_average (x : D → ℂ) (n : ℕ) :
    (Fintype.card (D → Fin (n+1)) : ℝ)⁻¹ •
      (∑ z : D → Fin (n+1), effect (pureCoord n (phaseVector x z))) =
      diagonal (fun t => (Complex.normSq (pureCoord n x t) : ℂ)) := by
  rw [phase_sum,inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end RayForms
#print axioms RayForms.phase_coord
#print axioms RayForms.phase_effect
#print axioms RayForms.phase_sum
#print axioms RayForms.phase_average
