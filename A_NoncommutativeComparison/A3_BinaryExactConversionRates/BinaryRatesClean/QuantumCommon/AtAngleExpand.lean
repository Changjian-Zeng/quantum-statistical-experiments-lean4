import QuantumCommon.AtAnglePower
import QuantumCommon.AtAnglePack
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I D : Type} [Fintype I] [Fintype D] {Z s : Fin 2 → Sq I}
    {P : Fin 2 → D → Sq I} {E : D → Sq I} {v : Fin 2 → D → ℝ} {c : D → ℝ}

theorem AtAngle.PU {P Q E : Sq I} {t : ℝ} (h : AtAngle P Q E t) :
    P * atAngleU E Q t = atAngleU E Q t := by
  rw [atAngleU, Matrix.mul_smul, ← Matrix.mul_assoc, h.PE]

theorem AtAngleTags.action (h : AtAngleTags Z s P E v c) (hZ : ∀ i, IsQuantumState (Z i))
    (x y : ℝ) (g : D) :
    atAnglePower (Z 0) x * atAngleU (E g) (P 1 g) (c g) * atAnglePower (Z 1) y =
      (((v 0 g)^(x/2) * (v 1 g)^(y/2) : ℝ):ℂ) • atAngleU (E g) (P 1 g) (c g) := by
  obtain ⟨_,_,_,_,a,ea⟩ := atAngle_power_spec (hZ 0).1
  obtain ⟨_,_,_,_,b,eb⟩ := atAngle_power_spec (hZ 1).1
  let U := atAngleU (E g) (P 1 g) (c g)
  have hp : Z 0 * P 0 g = (v 0 g:ℂ) • P 0 g := by
    simpa [conjTranspose_smul,(hZ 0).1.isHermitian.eq,(h.ha g).pH.eq] using
      congrArg Matrix.conjTranspose (h.hv 0 g)
  have hu : P 0 g * U = U := (h.ha g).PU
  have hw : U * P 1 g = U := (h.ha g).UQ
  have hl : Z 0 * U = (v 0 g:ℂ) • U := by
    calc
      _ = Z 0 * (P 0 g * U) := by rw [hu]
      _ = _ := by rw [← Matrix.mul_assoc,hp,Matrix.smul_mul,hu]
  have hr : U * Z 1 = (v 1 g:ℂ) • U := by
    calc
      _ = U * P 1 g * Z 1 := by rw [hw]
      _ = _ := by rw [Matrix.mul_assoc,h.hv,Matrix.mul_smul,hw]
  rw [ea,eb,a.eval_left (h.hpos 0 g) hl x,Matrix.smul_mul,
    b.eval_right (h.hpos 1 g) hr y,smul_smul,Complex.ofReal_mul]

theorem AtAngleTags.expand (h : AtAngleTags Z s P E v c) (hZ : ∀ i, IsQuantumState (Z i))
    (x y : ℝ) :
    atAnglePower (Z 0) x * atAnglePower (Z 1) y =
      ∑ g, (((v 0 g)^(x/2) * (v 1 g)^(y/2) * c g : ℝ):ℂ) •
        atAngleU (E g) (P 1 g) (c g) := by
  obtain ⟨_,_,_,_,a,ea⟩ := atAngle_power_spec (hZ 0).1
  obtain ⟨_,_,_,_,b,eb⟩ := atAngle_power_spec (hZ 1).1
  have he : atAnglePower (Z 0) x * atAnglePower (Z 1) y =
      atAnglePower (Z 0) x * (s 0 * s 1) * atAnglePower (Z 1) y := by
    rw [ea,eb,← Matrix.mul_assoc,a.eval_support_right (h.hs 0) (h.hsZ 0),
      Matrix.mul_assoc,b.eval_support (h.hsZ 1)]
  rw [he,h.hpart,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,h.action hZ,smul_smul,Complex.ofReal_mul,
    mul_comm (c g:ℂ)]
  simp only [Complex.ofReal_mul]

end QuantumCommon
