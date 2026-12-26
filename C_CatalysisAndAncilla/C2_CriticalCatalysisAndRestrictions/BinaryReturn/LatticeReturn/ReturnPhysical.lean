import LatticeReturn.ReturnKernel

noncomputable section
namespace LatticeReturn
open Real Filter Matrix QuantumCommon AuxiliaryRadius FlagCriteria.Radius BlockDiagMemory
open scoped Kronecker

variable {C D : Step} {J : ℝ}

theorem fixed_of_integer (h : Contact C D J) {n m : ℕ} (hm : m ≤ n)
    (r : ℝ) (hr : 0 < r)
    (cmp : ∀ j : ℤ, 0 ≤ j → j ≤ (m:ℤ) + nearest (r*√(n:ℝ)) →
      C.S n (nearest (r*√(n:ℝ))) j ≤
        exp (((n-m:ℕ):ℝ)*J) * D.S m (nearest (r*√(n:ℝ))) j) :
    fixedBlocks C.diagonal D.diagonal (classicalRegister (weights r n)) n m := by
  have hl : 0 ≤ nearest (r*√(n:ℝ)) := by
    rw [nearest,ite_eq_right (not_lt.mpr (by positivity : 0 ≤ r*√(n:ℝ)))]
    exact Int.floor_nonneg.mpr (by positivity)
  unfold fixedBlocks
  simp only [Step.diagonal_words]
  exact (RowLists.kernel_iff _ _).mpr (ReturnGrid.kernel_of_integer h hm hl cmp)

theorem implemented_of_integer (h : Contact C D J) (d : ℕ)
    (tests : ∀ r : ℝ, 0 < r → Comparison (C.variance 0) (D.variance 0) r ((d:ℝ)*J) →
      ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, 0 ≤ j →
        j ≤ ((n-d : ℕ) : ℤ) + nearest (r*√(n:ℝ)) →
        C.S n (nearest (r*√(n:ℝ))) j ≤ exp ((d:ℝ)*J) * D.S (n-d) (nearest (r*√(n:ℝ))) j) :
    Implemented C.diagonal D.diagonal d (C.variance 0) (D.variance 0) ((d:ℝ)*J) := by
  intro r hr _ cmp
  filter_upwards [tests r hr cmp,eventually_ge_atTop d] with n hn hd
  apply fixed_of_integer h (Nat.sub_le _ _) r hr
  rw [Nat.sub_sub_self hd]
  exact hn

namespace ReturnGrid

def separate (I U K : Type) (n : ℕ) :
    ((Fin n → I × U) × K) ≃ (((Fin n → I) × K) × (Fin n → U)) where
  toFun x := ((fun i => (x.1 i).1,x.2),fun i => (x.1 i).2)
  invFun y := (fun i => (y.1.1 i,y.2 i),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem separate_tensor {I U K : Type} (X : Matrix I I ℂ) (T : Matrix U U ℂ)
    (R : Matrix K K ℂ) (n : ℕ) :
    tensorPowerMat (X ⊗ₖ T) n ⊗ₖ R =
      ((tensorPowerMat X n ⊗ₖ R) ⊗ₖ tensorPowerMat T n).submatrix
        (separate I U K n) (separate I U K n) := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,tensorPowerMat_apply,
    Finset.prod_mul_distrib,separate,Equiv.coe_fn_mk]
  ring

end ReturnGrid

variable {I O U K : Type} [Fintype I] [Fintype O] [Fintype U] [Fintype K]
    [DecidableEq I] [DecidableEq O] [DecidableEq U] [DecidableEq K]
    {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {R : Fin 2 → Matrix K K ℂ}

theorem fixed_tensor (T : Fin 2 → Matrix U U ℂ) (ht : ∀ i, (T i).trace = 1)
    {n m : ℕ} (le : m ≤ n) (e : fixedBlocks X Y R n m) :
    fixedBlocks (fun i => X i ⊗ₖ T i) (fun i => Y i ⊗ₖ T i) R n m := by
  unfold fixedBlocks at e ⊢
  have t := discard_power T ht le
  unfold plainBlocks at t
  obtain ⟨Φ,hΦ⟩ := exact_kron e t
  refine ⟨relabel (ReturnGrid.separate I U K n) (ReturnGrid.separate O U K m) Φ,fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [ReturnGrid.separate_tensor,ReturnGrid.separate_tensor,relabel_apply,hΦ i]

theorem implemented_tensor (T : Fin 2 → Matrix U U ℂ) (ht : ∀ i, (T i).trace = 1)
    {d : ℕ} {u v B : ℝ} (e : Implemented X Y d u v B) :
    Implemented (fun i => X i ⊗ₖ T i) (fun i => Y i ⊗ₖ T i) d u v B := by
  intro r hr b cmp
  filter_upwards [e r hr b cmp] with n hn
  exact fixed_tensor T ht (Nat.sub_le _ _) hn

end LatticeReturn
