import QuantumSpectral.StrongDimension
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Unitary tensor powers span all matrix tensor powers. -/
noncomputable section

namespace QuantumSpectral
open Matrix Set ZeroInterDuality

variable {m n : ℕ}

private theorem dual_entries (L : Module.Dual ℂ (Space m)) (A : Space m) :
    L A = ∑ i, ∑ j, A i j * L (Matrix.single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- A linear functional on tensor powers vanishing at infinitely many
parameters vanishes along the entire polynomial curve. -/
private theorem extend_word (L : Module.Dual ℂ (Space (m^n))) (F : ℂ → Space m)
    (P : Fin m → Fin m → Polynomial ℂ)
    (hp : ∀ z i j, (P i j).eval z = F z i j)
    {s : Set ℂ} (hs : s.Infinite) (h : ∀ z ∈ s, L (matTensorPow (F z) n) = 0)
    (w : ℂ) : L (matTensorPow (F w) n) = 0 := by
  let e := tupleEquivPow m n
  let Q (i j : Fin (m^n)) := ∏ t : Fin n, P (e i t) (e j t)
  let R := ∑ i, ∑ j, Q i j * Polynomial.C (L (Matrix.single i j 1))
  have he (z : ℂ) : R.eval z = L (matTensorPow (F z) n) := by
    rw [dual_entries]
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have a := matTensorPow_apply_tuple (F z) n (e i) (e j)
    simp only [Q, Polynomial.eval_prod, hp]
    dsimp [e] at a
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at a
    rw [a]
  have hz := R.eq_zero_of_infinite_isRoot (hs.mono (fun z hz => (he z).trans (h z hz)))
  rw [← he, hz, Polynomial.eval_zero]

private theorem phases_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let f (t : ℝ) := (Circle.exp t : ℂ)
  have hi : InjOn f (Icc 0 Real.pi) := by
    intro a ha b hb h
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) ha hb (Subtype.ext h)
  exact ((Icc_infinite Real.pi_pos).image hi).mono (by
    rintro _ ⟨t, _, rfl⟩
    exact Circle.norm_coe _)

private theorem extend_diagonal (L : Module.Dual ℂ (Space (m^n)))
    (U : Matrix.unitaryGroup (Fin m) ℂ)
    (h : ∀ A : Space m, A ∈ Matrix.unitaryGroup (Fin m) ℂ → L (matTensorPow A n) = 0)
    (s : Finset (Fin m)) (d : Fin m → ℂ) (hd : ∀ i ∉ s, ‖d i‖ = 1) :
    L (matTensorPow (U.val * diagonal d * U.valᴴ) n) = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have hu : diagonal d ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', hd i (by simp)]
      simp
    have hv : U.valᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact U.property.1
    exact h _ ((Matrix.unitaryGroup _ _).mul_mem
      ((Matrix.unitaryGroup _ _).mul_mem U.property hu) hv)
  | @insert a s _ ih =>
    let F (z : ℂ) := U.val * diagonal (Function.update d a z) * U.valᴴ
    let p (k : Fin m) := if k = a then Polynomial.X else Polynomial.C (d k)
    let P (i j : Fin m) :=
      ∑ k, Polynomial.C (U.val i k) * p k * Polynomial.C (U.valᴴ k j)
    have hp (z : ℂ) (i j : Fin m) : (P i j).eval z = F z i j := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, F]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal]
      by_cases hk : k = a <;> simp [p, hk]
    have hz (z : ℂ) (hZ : ‖z‖ = 1) : L (matTensorPow (F z) n) = 0 := by
      apply ih
      intro i hi
      by_cases e : i = a
      · simpa [e] using hZ
      · rw [Function.update_of_ne e]
        exact hd i (by simp [e, hi])
    simpa only [F, Function.update_eq_self] using
      extend_word L F P hp phases_infinite hz (d a)

/-- Every tensor power lies in the complex linear span of unitary tensor
powers of the same length, including length zero. -/
theorem unitary_span (X : Space m) (n : ℕ) :
    matTensorPow X n ∈ Submodule.span ℂ
      (Set.range fun U : Matrix.unitaryGroup (Fin m) ℂ => matTensorPow U.val n) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  have hu (A : Space m) (ha : A ∈ Matrix.unitaryGroup (Fin m) ℂ) :
      L (matTensorPow A n) = 0 :=
    (Submodule.mem_dualAnnihilator L).mp hL _ (Submodule.subset_span ⟨⟨A, ha⟩, rfl⟩)
  have hh (A : Space m) (ha : A.IsHermitian) : L (matTensorPow A n) = 0 := by
    have he : A = ha.eigenvectorUnitary.val *
        diagonal (fun i => (ha.eigenvalues i : ℂ)) * ha.eigenvectorUnitary.valᴴ :=
      ha.spectral_theorem
    rw [he]
    exact extend_diagonal L _ hu Finset.univ _ (by simp)
  let A : Space m := realPart X
  let B : Space m := imaginaryPart X
  let F (z : ℂ) := A + z • B
  let P (i j : Fin m) := Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)
  have hp (z : ℂ) (i j : Fin m) : (P i j).eval z = F z i j := by
    simp [P, F]
    rw [mul_comm (B i j)]
  have hs : (range Complex.ofReal).Infinite :=
    (infinite_range_iff Complex.ofReal_injective).mpr inferInstance
  have hz (z : ℂ) (hZ : z ∈ range Complex.ofReal) : L (matTensorPow (F z) n) = 0 := by
    obtain ⟨r, rfl⟩ := hZ
    have ha : A.IsHermitian := (realPart X).property
    have hb : B.IsHermitian := (imaginaryPart X).property
    exact hh _ (ha.add (hb.smul (show IsSelfAdjoint (r : ℂ) by simp [IsSelfAdjoint])))
  have he : F Complex.I = X := realPart_add_I_smul_imaginaryPart X
  rw [← he]
  exact extend_word L F P hp hs hz Complex.I

end QuantumSpectral
