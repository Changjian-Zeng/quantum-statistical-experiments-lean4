import QuantumCommon.KrausRange
import QuantumCommon.PairedAssembly

/-! Transport of input supports along each branch of a channel. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

/-- The input factorization and the output fixed space suffice, even for
rectangular input columns. -/
theorem carry_columns {τ : Type} [Fintype τ] [DecidableEq τ] (Φ : CPTPMap ι ο)
    {X : Matrix ι ι ℂ} {T : Matrix ο ο ℂ} {W : Matrix ι τ ℂ}
    (hx : X.PosSemidef) (hw : ∃ D, X * D = W) (ht : T * Φ.apply X = Φ.apply X)
    (j : Fin Φ.krausLen) :
    T * Φ.kraus j * W = Φ.kraus j * W := by
  obtain ⟨D, rfl⟩ := hw
  rw [Matrix.mul_assoc T]
  apply Matrix.ext_of_mulVec_single
  intro a
  have ha : (X * D) *ᵥ Pi.single a 1 ∈ LinearMap.range X.mulVecLin :=
    ⟨D *ᵥ Pi.single a 1, by rw [mulVecLin_apply, mulVec_mulVec]⟩
  obtain ⟨v, hv⟩ := kraus_mem_range Φ hx j ha
  rw [mulVecLin_apply] at hv
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hv, mulVec_mulVec, ht]

/-- The same physical Kraus family carries both rows to their respective
supports. No equality of the two ambient dimensions is required. -/
theorem carry_support (Φ : CPTPMap ι ο)
    {X S : Fin 2 → Matrix ι ι ℂ} {Y T : Fin 2 → Matrix ο ο ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hs : layerSupport X S) (ht : layerSupport Y T)
    (h : ∀ i, Φ.apply (X i) = Y i) (i : Fin 2) (j : Fin Φ.krausLen) :
    T i * Φ.kraus j * S i = Φ.kraus j * S i :=
  carry_columns Φ (hx i) (hs i).2.2 (by rw [h i, (ht i).2.1]) j

/-- A supported input frame lands inside the corresponding output support. -/
theorem carry_support_on {τ : Type} (Φ : CPTPMap ι ο)
    {X S : Fin 2 → Matrix ι ι ℂ} {Y T : Fin 2 → Matrix ο ο ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hs : layerSupport X S) (ht : layerSupport Y T)
    (h : ∀ i, Φ.apply (X i) = Y i) (i : Fin 2) (U : Matrix ι τ ℂ) (hu : S i * U = U)
    (j : Fin Φ.krausLen) :
    T i * (Φ.kraus j * U) = Φ.kraus j * U := by
  have he := congrArg (fun M => M * U) (carry_support Φ hx hs ht h i j)
  simpa only [Matrix.mul_assoc, hu] using he

end QuantumCommon
