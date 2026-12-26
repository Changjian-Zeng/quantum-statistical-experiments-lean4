import QuantumCommon.JdDiag
import QuantumCommon.FcOneBlocks

/-! Two equal-width coordinate families with a single off-diagonal equality. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {I J O E : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq O] [Nonempty O]

theorem atForward_join (A : Fin 2 → Matrix J I ℂ) (T : Fin 2 → Sq I)
    (Y : Fin 2 → Sq O) (L : E → Fin 2 → Matrix O I ℂ)
    (hx : ∀ i, (A i * T i * (A i)ᴴ).trace = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    (ho : ∑ e, (L e 0)ᴴ * L e 1 = (A 0)ᴴ * A 1)
    (hp : ∀ i, ∑ e, (L e i)ᴴ * L e i ≤ (A i)ᴴ * A i)
    (hz : ∀ i, ∑ e, L e i * T i * (L e i)ᴴ ≤ Y i) :
    Exact (fun i => A i * T i * (A i)ᴴ) Y := by
  let B := assemble (δ := fun _ : Fin 2 => I) A
  let V := fun e => assemble (δ := fun _ : Fin 2 => I) (L e)
  let G := Bᴴ * B - ∑ e, (V e)ᴴ * V e
  have gr (i j : Fin 2) :
      G.submatrix (Sigma.mk i) (Sigma.mk j) =
        (A i)ᴴ * A j - ∑ e, (L e i)ᴴ * L e j := by
    ext x y : 1
    simp only [G, submatrix_apply, Matrix.sub_apply, Matrix.sum_apply]
    rfl
  refine jdDiag_exact B T Y V hx hy ?_ ?_ (fun i => Matrix.le_iff.mp (hz i))
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    change i ≠ j at h
    have h' : ∑ e, (L e 1)ᴴ * L e 0 = (A 1)ᴴ * A 0 := by
      simpa only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose ho
    have he : ∑ e, (L e i)ᴴ * L e j = (A i)ᴴ * A j := by
      fin_cases i <;> fin_cases j
      · exact False.elim (h rfl)
      · exact ho
      · exact h'
      · exact False.elim (h rfl)
    change G.submatrix (Sigma.mk i) (Sigma.mk j) x y = 0
    rw [gr, he, sub_self]
    rfl
  · intro i
    change (G.submatrix (Sigma.mk i) (Sigma.mk i)).PosSemidef
    rw [gr]
    exact Matrix.le_iff.mp (hp i)

end QuantumCommon
