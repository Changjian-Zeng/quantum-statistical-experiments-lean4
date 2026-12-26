import OrbitTensorBlocks
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

noncomputable section
namespace LieMemory
open Matrix Module Function BlockDiagMemory NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d m : ℕ}

def wordProduct (F : Fin m → Space d) : TensorMat d m :=
  Matrix.of fun x y => ∏ i, F i (x i) (y i)

theorem wordProduct_const (A : Space d) :
    wordProduct (fun _ : Fin m => A) = tensorPowerMat A m := rfl

theorem wordProduct_mul (F L : Fin m → Space d) :
    wordProduct F * wordProduct L = wordProduct (fun i => F i * L i) := by
  ext x y
  simp only [wordProduct,Matrix.mul_apply,of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => F i (x i) j * L i j (y i))).symm

theorem site_wordProduct (i : Fin m) (X : Space d) :
    siteMatrix i X = wordProduct (fun k => if k = i then X else 1) := by
  ext x y
  change (if update x i (y i) = y then X (x i) (y i) else 0) =
    ∏ k, (if k = i then X else (1 : Space d)) (x k) (y k)
  by_cases e : update x i (y i) = y
  · simp only [e,ite_true]
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ ne
      have same : x k = y k := by simpa only [update_of_ne ne] using congrFun e k
      simp only [ne,ite_false]
      change (1 : Matrix (Fin d) (Fin d) ℂ) (x k) (y k) = 1
      rw [same,Matrix.one_apply_eq]
    · simp
  obtain ⟨k,hk⟩ := Function.ne_iff.mp e
  have ne : k ≠ i := by intro h; subst k; simp at hk
  rw [update_of_ne ne] at hk
  rw [Finset.prod_eq_zero (Finset.mem_univ k)]
  · simp [e]
  · simp [ne,hk]

theorem site_one (i : Fin m) : siteMatrix i (1 : Space d) = 1 := by
  rw [site_wordProduct]
  simp only [ite_self,wordProduct_const,tensorPowerMat_one]

def siteHom (i : Fin m) : Space d →+* TensorMat d m where
  toFun := siteMatrix i
  map_one' := site_one _
  map_mul' := site_product _
  map_zero' := map_zero _
  map_add' := map_add _

theorem site_exp (i : Fin m) (X : Space d) :
    exp (siteMatrix i X) = siteMatrix i (exp X) := by
  have c : Continuous (siteHom (d := d) i) :=
    (siteMatrix (d := d) i).continuous_of_finiteDimensional
  let _ : NormedAlgebra ℚ (Space d) := NormedAlgebra.restrictScalars ℚ ℂ (Space d)
  exact (NormedSpace.map_exp (siteHom i) c X).symm

theorem partial_exp (s : Finset (Fin m)) (X : Space d) :
    exp (∑ i ∈ s, siteMatrix i X) =
      wordProduct (fun i => if i ∈ s then exp X else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,exp_zero,Finset.notMem_empty,ite_false,
      wordProduct_const,tensorPowerMat_one]
  | @insert i s hi ih =>
    have comm : Commute (siteMatrix i X) (∑ j ∈ s, siteMatrix j X) :=
      Commute.sum_right _ _ _ fun j hj => tensor_site_commute (i := i) (j := j)
        (fun e => hi (e.symm ▸ hj)) X X
    rw [Finset.sum_insert hi,Matrix.exp_add_of_commute _ _ comm,site_exp,
      ih,site_wordProduct,wordProduct_mul]
    apply congrArg wordProduct
    funext k
    by_cases e : k = i
    · subst k; simp [hi]
    · simp [e]

theorem tensor_exp (X : Space d) (m : ℕ) :
    exp (tensorMatrix m X) = tensorPowerMat (exp X) m := by
  rw [tensor_expand,partial_exp]
  simp only [Finset.mem_univ,ite_true,wordProduct_const]

theorem scaled_log_exp {A : Space d} (hA : IsStrictlyPositive A) (r : ℝ) :
    exp (r • CFC.log A) = cfc (fun x : ℝ => x ^ r) A := by
  have nz : ∀ x ∈ spectrum ℝ A, x ≠ 0 := by grind
  have cont : ContinuousOn Real.log (spectrum ℝ A) := by fun_prop
  have self : IsSelfAdjoint (r • CFC.log A) := by cfc_tac
  rw [← CFC.real_exp_eq_normedSpace_exp self,CFC.log,← cfc_const_mul r Real.log A cont,
      ← cfc_comp' Real.exp (fun x => r * Real.log x) A (by fun_prop)]
  apply cfc_congr
  intro x hx
  have p : 0 < x := by grind
  change Real.exp (r * Real.log x) = x ^ r
  rw [Real.rpow_def_of_pos p,mul_comm]

end LieMemory
