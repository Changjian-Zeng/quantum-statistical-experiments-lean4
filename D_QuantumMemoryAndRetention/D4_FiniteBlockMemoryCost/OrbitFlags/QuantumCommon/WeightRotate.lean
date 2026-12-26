import QuantumCommon.WeightTensor
import QuantumCommon.OrbitPhysicalProd
import QuantumCommon.OrbitUpper

/-! Product coordinates and independent qubit memory instruments. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {ι τ κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ] {k l n m : ℕ}

/-- Reassociate and change all three bases while preserving the branch
bound on the joint register. -/
theorem weight_rotate_three (X : σ → Matrix ι ι ℂ) (Y : σ → Matrix τ τ ℂ)
    (D : σ → Matrix κ κ ℂ) (U : Matrix ι ι ℂ) (V : Matrix τ τ ℂ)
    (W : Matrix κ κ ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (h : RankExact k (fun i => (X i ⊗ₖ Y i) ⊗ₖ D i) (fun i => (X i ⊗ₖ Y i) ⊗ₖ D i)) :
    RankExact k (fun i => (Uᴴ * X i * U) ⊗ₖ ((Vᴴ * Y i * V) ⊗ₖ (Wᴴ * D i * W)))
      (fun i => (Uᴴ * X i * U) ⊗ₖ ((Vᴴ * Y i * V) ⊗ₖ (Wᴴ * D i * W))) := by
  let e := Equiv.prodAssoc ι τ κ
  have he (i : σ) : reindex e e ((X i ⊗ₖ Y i) ⊗ₖ D i) = X i ⊗ₖ (Y i ⊗ₖ D i) := by
    ext x y
    simp [e, reindex_apply, kroneckerMap_apply, mul_assoc]
  have h' := (rankExact_reindex e _).mp h
  simp only [he] at h'
  have hvw : (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hv, hw, one_kronecker_one]
  simpa only [conjTranspose_kronecker, ← mul_kronecker_mul] using
    rankExact_prod_unitary X (fun i => Y i ⊗ₖ D i) U (V ⊗ₖ W) hu hvw h'

theorem rankExact_mono {X : σ → Matrix ι ι ℂ} {Y : σ → Matrix τ τ ℂ}
    (hkl : k ≤ l) (h : RankExact k X Y) : RankExact l X Y := by
  obtain ⟨Φ, hr, hx⟩ := h
  exact ⟨Φ, fun j => (hr j).trans hkl, hx⟩

/-- The two instruments may use different word lengths. -/
theorem rankExact_qubit_pair_upper (X Y : σ → Matrix (Fin 2) (Fin 2) ℂ)
    (hx : ∀ i, (X i).IsHermitian) (hy : ∀ i, (Y i).IsHermitian)
    (hk : (n+1)*(m+1) ≤ k) :
    RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) m)
      (fun i => tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) m) := by
  exact rankExact_mono hk (rankExact_product
    ((memory_rank_iff _ _ _).mp (qubit_power_memory_upper X hx le_rfl))
    ((memory_rank_iff _ _ _).mp (qubit_power_memory_upper Y hy le_rfl)))

end QuantumCommon
