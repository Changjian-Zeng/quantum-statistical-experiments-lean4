import NcCostBase

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

omit [DecidableEq O] in
theorem super_apply [Fintype D] [Fintype I]
    (f : Matrix (Space m D I) (Space m D I) ℂ →ₗ[ℂ] Matrix (Space m D O) (Space m D O) ℂ)
    (X : Matrix (Space m D I) (Space m D I) ℂ) (x : OpIndex m D O) :
    f X (opPair m D O x).1 (opPair m D O x).2 =
      ∑ y, SuperMat m D I O f x y * X (opPair m D I y).1 (opPair m D I y).2 := by
  have hh : X = ∑ y : OpIndex m D I, X (opPair m D I y).1 (opPair m D I y).2 •
      Matrix.single (opPair m D I y).1 (opPair m D I y).2 (1:ℂ) := by
    refine (Matrix.matrix_eq_sum_single X).trans ?_
    have hu := (opPair m D I).sum_comp (fun z => X z.1 z.2 • Matrix.single z.1 z.2 (1:ℂ))
    conv_rhs at hu => rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ hu.symm
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ext a b
    simp [Matrix.single_apply]
  conv_lhs => rw [hh]
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,of_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq P] in
theorem super_comp [Fintype D] [Fintype O]
    (f : Matrix (Space m D O) (Space m D O) ℂ →ₗ[ℂ] Matrix (Space m D P) (Space m D P) ℂ)
    (g : Matrix (Space m D I) (Space m D I) ℂ →ₗ[ℂ] Matrix (Space m D O) (Space m D O) ℂ) :
    SuperMat m D I P (f.comp g) = SuperMat m D O P f * SuperMat m D I O g := by
  ext x y
  exact super_apply f (g (Matrix.single (opPair m D I y).1 (opPair m D I y).2 1)) x

theorem super_injective (m : ℕ) (D I O : Type)
    [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] :
    Function.Injective (SuperMat m D I O) := by
  intro f g he
  apply LinearMap.ext
  intro X
  ext a b
  obtain ⟨x,hx⟩ := (opPair m D O).surjective (a,b)
  have hu := super_apply f X x
  rw [he,← super_apply g,hx] at hu
  exact hu

end NoncommutingTargetRates
