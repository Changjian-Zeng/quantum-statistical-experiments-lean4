import SpectralReturn.Core

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn BlockDiagMemory QuantumCommon
open scoped Kronecker
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def Spec.join (a : Spec I) (c : Spec O) : Spec (I × O) where
  U := a.U ⊗ₖ c.U
  left := by rw [conjTranspose_kronecker,← mul_kronecker_mul,a.left,c.left,one_kronecker_one]
  right := by rw [conjTranspose_kronecker,← mul_kronecker_mul,a.right,c.right,one_kronecker_one]
  val i := a.val i.1 * c.val i.2
  nn i := mul_nonneg (a.nn _) (c.nn _)

theorem Spec.join_op (a : Spec I) (c : Spec O) :
    (a.join c).op = a.op ⊗ₖ c.op := by
  unfold op
  simp only [join,conjTranspose_kronecker]
  rw [mul_kronecker_mul,mul_kronecker_mul]
  rw [show diagonal (fun i => (a.val i : ℂ)) ⊗ₖ diagonal (fun i => (c.val i : ℂ)) =
    diagonal (fun i : I × O => ((a.val i.1 * c.val i.2 : ℝ) : ℂ)) from ReturnGrid.diag_tensor _ _]

def Spec.power (a : Spec I) (n : ℕ) : Spec (Fin n → I) where
  U := tensorPowerMat a.U n
  left := by rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,a.left,tensorPowerMat_one]
  right := by rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,a.right,tensorPowerMat_one]
  val := law a.val n
  nn i := Finset.prod_nonneg (fun _ _ => a.nn _)

theorem Spec.power_op (a : Spec I) (n : ℕ) :
    (a.power n).op = tensorPowerMat a.op n := by
  simp only [op,power,tensorPowerMat_conjTranspose,← law_diag,tensorPowerMat_mul]

theorem wt_join (a b : Spec I) (c d : Spec O) (i j : I) (k l : O) :
    wt (a.join c) (b.join d) (i,k) (j,l) = wt a b i j * wt c d k l := by
  simp only [wt,Spec.join,conjTranspose_kronecker,← mul_kronecker_mul,kronecker_apply,
    norm_mul,Real.sqrt_mul (a.nn _),Real.sqrt_mul (b.nn _)]
  ring

theorem wt_nn (a b : Spec I) (i j : I) : 0 ≤ wt a b i j := by unfold wt; positivity

theorem posn_join (a b : Spec I) (c d : Spec O) (i j : I) (k l : O)
    (nz : wt a b i j * wt c d k l ≠ 0) :
    posn (a.join c) (b.join d) (i,k) (j,l) = posn a b i j + posn c d k l := by
  have f : a.val i ≠ 0 := fun e => nz (by simp [wt,e])
  have g : b.val j ≠ 0 := fun e => nz (by simp [wt,e])
  have x : c.val k ≠ 0 := fun e => nz (by simp [wt,e])
  have y : d.val l ≠ 0 := fun e => nz (by simp [wt,e])
  simp only [posn,Spec.join,Real.log_mul f x,Real.log_mul g y]
  ring

theorem wt_power (a b : Spec I) (n : ℕ) (i j : Fin n → I) :
    wt (a.power n) (b.power n) i j = ∏ k, wt a b (i k) (j k) := by
  simp only [wt,Spec.power,tensorPowerMat_conjTranspose,tensorPowerMat_mul,tensorPowerMat_apply,
    law,norm_prod,Finset.prod_mul_distrib,Finset.prod_pow,
    Real.sqrt_prod _ (fun k _ => a.nn (i k)),Real.sqrt_prod _ (fun k _ => b.nn (j k))]

theorem posn_power (a b : Spec I) (n : ℕ) (i j : Fin n → I)
    (nz : (∏ k, wt a b (i k) (j k)) ≠ 0) :
    posn (a.power n) (b.power n) i j = ∑ k, posn a b (i k) (j k) := by
  have h := Finset.prod_ne_zero_iff.mp nz
  have g (k : Fin n) (hk : k ∈ Finset.univ) : a.val (i k) ≠ 0 :=
    fun e => h k hk (by simp [wt,e])
  have f (k : Fin n) (hk : k ∈ Finset.univ) : b.val (j k) ≠ 0 :=
    fun e => h k hk (by simp [wt,e])
  simp only [posn,Spec.power,law,Real.log_prod g,Real.log_prod f,Finset.sum_sub_distrib]

end SpectralReturn
