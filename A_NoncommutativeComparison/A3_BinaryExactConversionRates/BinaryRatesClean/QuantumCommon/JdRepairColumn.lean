import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I O E τ : Type} {δ : τ → Type} [∀ i, DecidableEq (δ i)]
    [Fintype I] [Fintype O] [Fintype E] [∀ i, Fintype (δ i)]

/-- A single output Kraus column for each edge. -/
def jdRepairColumn (d : (i : τ) → E → δ i) (U : τ → E → O → ℂ)
    (e : E) : Matrix O (Σ i, δ i) ℂ :=
  Matrix.of fun x y => if y.2 = d y.1 e then U y.1 e x else 0

variable (d : (i : τ) → E → δ i) (U : τ → E → O → ℂ)

omit [Fintype E] [∀ i, Fintype (δ i)] in
theorem jdRepair_colGram (e : E) (i j : τ) (s : δ i) (t : δ j) :
    ((jdRepairColumn d U e)ᴴ * jdRepairColumn d U e) ⟨i,s⟩ ⟨j,t⟩ =
      if s = d i e then if t = d j e then star (U i e) ⬝ᵥ U j e else 0 else 0 := by
  by_cases hs : s = d i e <;> by_cases ht : t = d j e <;>
    simp [Matrix.mul_apply,jdRepairColumn,hs,ht,dotProduct]

omit [Fintype E] [Fintype O] in
theorem jdRepair_colOut (e : E) (i : τ) (p : δ i → ℂ) :
    columns (jdRepairColumn d U e) i * diagonal p * (columns (jdRepairColumn d U e) i)ᴴ =
      p (d i e) • vecProj (U i e) := by
  ext x y : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (d i e)]
  · simp [Matrix.mul_diagonal,columns,jdRepairColumn,vecProj_apply]
    ring
  · intro k _ hk
    simp [columns,jdRepairColumn,hk]
  · simp

omit [∀ i, Fintype (δ i)] in
theorem jdRepair_colPos (A : Matrix I (Σ i, δ i) ℂ) (i : τ)
    (ha : (columns A i)ᴴ * columns A i = 1)
    (hb : ∀ x : δ i, (∑ e, if x = d i e then star (U i e) ⬝ᵥ U i e else 0) ≤ 1) :
    ((Aᴴ*A - ∑ e, (jdRepairColumn d U e)ᴴ * jdRepairColumn d U e).submatrix
      (Sigma.mk i) (Sigma.mk i)).PosSemidef := by
  let f := fun x : δ i => ∑ e, if x = d i e then star (U i e) ⬝ᵥ U i e else 0
  have he : ((Aᴴ*A - ∑ e, (jdRepairColumn d U e)ᴴ * jdRepairColumn d U e).submatrix
      (Sigma.mk i) (Sigma.mk i)) = diagonal (fun x => 1-f x) := by
    ext x y : 1
    rw [submatrix_apply, Matrix.sub_apply, Matrix.sum_apply]
    have ha' : (Aᴴ*A) ⟨i,x⟩ ⟨i,y⟩ = (1 : Matrix (δ i) (δ i) ℂ) x y :=
      congrArg (fun B => B x y) ha
    rw [ha']
    simp only [jdRepair_colGram]
    by_cases h : x = y
    · subst y
      simp [f]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : x = d i e <;> simp [h]
    · rw [diagonal_apply_ne _ h, Matrix.one_apply_ne h, Finset.sum_eq_zero,sub_zero]
      intro e _
      by_cases hx : x = d i e
      · simp [hx, show y ≠ d i e from fun he => h (hx.trans he.symm)]
      · simp [hx]
  rw [he]
  exact PosSemidef.diagonal (fun x => sub_nonneg.mpr (hb x))

end QuantumCommon
