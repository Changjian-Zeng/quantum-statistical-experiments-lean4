import QuantumSpectral.Weighted
import ZeroInterDuality.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m k : ℕ} {A B : Mat (Fin m)} {X Y : Mat (Fin k)}

private theorem tensor_scale (C : Mat (Fin m)) (D : Mat (Fin k)) (a b : ℝ) :
    matTensor ((a : ℂ) • C) ((b : ℂ) • D) = ((a * b : ℝ) : ℂ) • matTensor C D := by
  ext i j
  simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

def prodBlocks (E : Blocks A) (G : Blocks X) : Blocks (matTensor A X) := by
  let e : Fin (E.size * G.size) ≃ Fin E.size × Fin G.size := finProdFinEquiv.symm
  let wt (p : Fin E.size × Fin G.size) := E.wt p.1 * G.wt p.2
  let P (p : Fin E.size × Fin G.size) := matTensor (E.proj p.1) (G.proj p.2)
  refine ⟨E.size * G.size, fun i => wt (e i), fun i => P (e i),
    fun i => mul_nonneg (E.nn _) (G.nn _), ?_, ?_, ?_⟩
  · intro i
    constructor
    · simp only [P, matTensor_conjTranspose, fun j => (E.hp j).1, fun j => (G.hp j).1]
    · simp only [P, matTensor_mul, fun j => (E.hp j).2, fun j => (G.hp j).2]
  · intro i j ne
    change P (e i) * P (e j) = 0
    unfold P
    rw [matTensor_mul]
    by_cases h : (e i).1 = (e j).1
    · have h' : (e i).2 ≠ (e j).2 := fun eq => ne (e.injective (Prod.ext h eq))
      rw [G.orth _ _ h']
      ext u v
      simp [matTensor_apply]
    · rw [E.orth _ _ h]
      ext u v
      simp [matTensor_apply]
  · refine (congrArg₂ matTensor E.eq G.eq).trans ?_
    have move := e.sum_comp (fun p => (wt p : ℂ) • P p)
    simp only [synth]
    rw [move, Fintype.sum_prod_type, matTensor_sum_left]
    simp only [matTensor_sum_right, tensor_scale, wt, P]

private theorem proj_im {C D : Mat (Fin m)} (hc : Proj C) (hd : Proj D) :
    (C * D).trace.im = 0 := by
  have pos := Matrix.posSemidef_conjTranspose_mul_self D
  rw [hd.1, hd.2] at pos
  rw [← proj_trace hc]
  exact (Complex.nonneg_iff.mp (pos.conjTranspose_mul_mul_same C).trace_nonneg).2.symm

variable (E : Blocks A) (F : Blocks B) (G : Blocks X) (H : Blocks Y)

private def tensorIndex : Points G H × Points E F ≃ Points (prodBlocks E G) (prodBlocks F H) where
  toFun z := (finProdFinEquiv (z.2.1, z.1.1), finProdFinEquiv (z.2.2, z.1.2))
  invFun z := (((finProdFinEquiv.symm z.1).2, (finProdFinEquiv.symm z.2).2),
    ((finProdFinEquiv.symm z.1).1, (finProdFinEquiv.symm z.2).1))
  left_inv z := by simp
  right_inv z := Prod.ext (finProdFinEquiv.apply_symm_apply z.1)
    (finProdFinEquiv.apply_symm_apply z.2)

theorem total_product (u v : ℝ) :
    total (prodBlocks E G) (prodBlocks F H) u v =
      ∑ p : Points G H, total E F (u * leftMass G H p) (v * rightMass G H p) := by
  rw [total, ← (tensorIndex E F G H).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [total]
  refine Finset.sum_congr rfl fun q _ => ?_
  have real := proj_im (E.hp q.1) (F.hp q.2)
  have route : tensorIndex E F G H (p,q) =
      (finProdFinEquiv (q.1, p.1), finProdFinEquiv (q.2, p.2)) := rfl
  rw [route]
  simp only [leftMass, rightMass, weight, prodBlocks,
    Equiv.symm_apply_apply, matTensor_mul, matTensor_trace, Complex.mul_re, real,
    zero_mul, sub_zero]
  congr 1 <;> ring

end QuantumSpectral
