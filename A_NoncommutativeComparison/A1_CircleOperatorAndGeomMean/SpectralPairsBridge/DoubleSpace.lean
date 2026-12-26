import TrianglePhase
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
namespace SpectralPairs
open Matrix

variable {n : ℕ}

def turn (U X : Mat n) := U * X * Uᴴ

theorem turn_herm {X : Mat n} (h : X.IsHermitian) (U : Mat n) :
    (turn U X).IsHermitian := by
  unfold IsHermitian turn
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]

theorem turn_det {U : Mat n} (h : Uᴴ * U = 1) (X : Mat n) : (turn U X).det = X.det := by
  rw [turn, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, h, det_one, one_mul]

theorem turn_trace {U : Mat n} (h : Uᴴ * U = 1) (X : Mat n) : (turn U X).trace = X.trace := by
  rw [turn, trace_mul_cycle, h, Matrix.one_mul]

theorem turn_scalar {U : Mat n} (h : Uᴴ * U = 1) (a : ℂ) :
    turn U (a • 1) = a • 1 := by
  rw [turn, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h]

theorem diagonalize {X Y : Mat n} (h : X.IsHermitian) (k : Y.IsHermitian)
    (e : X.charpoly = Y.charpoly) :
    ∃ (U V : Mat n) (w : Fin n → ℂ), Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      turn U X = diagonal w ∧ turn V Y = diagonal w := by
  refine ⟨(h.eigenvectorUnitary : Mat n)ᴴ, (k.eigenvectorUnitary : Mat n)ᴴ,
    RCLike.ofReal ∘ h.eigenvalues, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose]
    exact h.eigenvectorUnitary.property.2
  · rw [conjTranspose_conjTranspose]
    exact k.eigenvectorUnitary.property.2
  · rw [turn, conjTranspose_conjTranspose]
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  · rw [turn, conjTranspose_conjTranspose, (h.eigenvalues_eq_eigenvalues_iff k).mpr e]
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      k.conjStarAlgAut_star_eigenvectorUnitary

theorem scalar_anchor {X Y : Mat n} (h : X.IsHermitian) (k : Y.IsHermitian)
    (e : X.charpoly = Y.charpoly) (a : ℂ) : Both X (a • 1) Y (a • 1) := by
  obtain ⟨U,V,w,u,v,f,g⟩ := diagonalize h k e
  exact (both_unitary U u f (turn_scalar u a)).trans (both_unitary V v g (turn_scalar v a)).symm

def pairBlock (X : Mat 3) : Mat 2 := X.submatrix Fin.castSucc Fin.castSucc

def linkBlock (X : Mat 3) : Mat 2 :=
  Matrix.of fun i j => X i.castSucc 2 * X 2 j.castSucc

def extend (U : Mat 2) : Mat 3 :=
  !![U 0 0, U 0 1, 0; U 1 0, U 1 1, 0; 0, 0, 1]

theorem extend_unitary {U : Mat 2} (h : Uᴴ * U = 1) : (extend U)ᴴ * extend U = 1 := by
  have e (i j : Fin 2) := congrArg (fun X : Mat 2 => X i j) h
  have a := e 0 0
  have b := e 0 1
  have c := e 1 0
  have d := e 1 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extend, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at a b c d ⊢ <;>
    assumption

theorem extend_anchor {U : Mat 2} (h : Uᴴ * U = 1) (a b : ℂ) :
    turn (extend U) (diagonal ![a,a,b]) = diagonal ![a,a,b] := by
  have c : extend U * diagonal ![a,a,b] = diagonal ![a,a,b] * extend U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal_mul, mul_diagonal, extend, mul_comm]
  rw [turn, c, Matrix.mul_assoc, (Matrix.mul_eq_one_comm_of_equiv
    (Equiv.refl _)).mp (extend_unitary h), Matrix.mul_one]

theorem turn_pair (U : Mat 2) (X : Mat 3) :
    pairBlock (turn (extend U) X) = turn U (pairBlock X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pairBlock, turn, submatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, conjTranspose_apply] <;>
    simp [extend, Fin.castSucc]

theorem turn_link (U : Mat 2) (X : Mat 3) :
    linkBlock (turn (extend U) X) = turn U (linkBlock X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [linkBlock, turn, of_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, conjTranspose_apply] <;>
    simp [extend, Fin.castSucc] <;> ring

theorem turn_last (U : Mat 2) (X : Mat 3) :
    turn (extend U) X 2 2 = X 2 2 := by
  simp only [turn, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
  simp [extend]

theorem link_herm {X : Mat 3} (h : X.IsHermitian) : (linkBlock X).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [linkBlock, of_apply, star_mul, h.apply]

theorem link_det (X : Mat 3) : (linkBlock X).det = 0 := by
  simp only [det_fin_two, linkBlock, of_apply]
  ring

end SpectralPairs
