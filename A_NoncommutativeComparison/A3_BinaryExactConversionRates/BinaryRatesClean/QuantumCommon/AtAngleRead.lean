import QuantumCommon.AtAngleExpand
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I D : Type} [Fintype I] [Fintype D] {Z s : Fin 2 → Sq I}
    {P : Fin 2 → D → Sq I} {E : D → Sq I} {v : Fin 2 → D → ℝ} {c : D → ℝ}

theorem atAngle_power_herm {M : Sq I} (h : M.PosSemidef) (x : ℝ) :
    (atAnglePower M x).IsHermitian := by
  obtain ⟨_,_,_,_,a,ea⟩ := atAngle_power_spec h
  rw [ea]
  exact a.eval_star x

theorem AtAngleTags.read (h : AtAngleTags Z s P E v c) (hZ : ∀ i, IsQuantumState (Z i))
    (x y : ℝ) (g : D) :
    ((atAngleU (E g) (P 1 g) (c g))ᴴ *
      (atAnglePower (Z 0) x * atAnglePower (Z 1) y)).trace =
      (((E g).trace.re * ((v 0 g)^(x/2) * (v 1 g)^(y/2) * c g) : ℝ):ℂ) := by
  have hh := congrArg Matrix.conjTranspose (h.action hZ x y g)
  simp only [conjTranspose_mul, (atAngle_power_herm (hZ 0).1 x).eq,
    (atAngle_power_herm (hZ 1).1 y).eq, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal] at hh
  have ht : ((atAngleU (E g) (P 1 g) (c g))ᴴ).trace =
      ((E g).trace.re : ℂ) * (c g:ℂ) := by
    rw [trace_conjTranspose, (h.ha g).trU, (h.ha g).Etrace]
    simp
  rw [← Matrix.mul_assoc, trace_mul_comm, hh, trace_smul, smul_eq_mul, ht]
  simp only [Complex.ofReal_mul]
  ring

end QuantumCommon
