import QuantumCommon.OrbitSpanCat
import QuantumCommon.Join
import QuantumCommon.Factor

/-! Independent products of two rank-constrained channels and the
corresponding coordinate changes on tensor powers. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {ι τ κ σ : Type} {k l n : ℕ}

/-- Split each pair of letters into its two component words. -/
def weightSplit (ι τ : Type) (n : ℕ) :
    (Fin n → ι × τ) ≃ ((Fin n → ι) × (Fin n → τ)) where
  toFun w := (fun i => (w i).1, fun i => (w i).2)
  invFun w := fun i => (w.1 i, w.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem weight_tensor_split (A : Matrix ι ι ℂ) (B : Matrix τ τ ℂ) (n : ℕ) :
    reindex (weightSplit ι τ n) (weightSplit ι τ n) (tensorPowerMat (A ⊗ₖ B) n) =
      tensorPowerMat A n ⊗ₖ tensorPowerMat B n := by
  ext x y
  simp only [reindex_apply, submatrix_apply, weightSplit, Equiv.coe_fn_symm_mk,
    tensorPowerMat_apply, kroneckerMap_apply, Finset.prod_mul_distrib]

theorem weight_tensor_split_aux (A : Matrix ι ι ℂ) (B : Matrix τ τ ℂ)
    (D : Matrix κ κ ℂ) (n : ℕ) :
    let e := (weightSplit ι τ n).prodCongr (Equiv.refl κ)
    reindex e e (tensorPowerMat (A ⊗ₖ B) n ⊗ₖ D) =
      (tensorPowerMat A n ⊗ₖ tensorPowerMat B n) ⊗ₖ D := by
  dsimp only
  rw [← weight_tensor_split]
  rfl

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- Factor each Gram matrix first. The product then has a factor with
at most k times l rows, including when either bound is zero. -/
theorem weight_tensor_rank {A : Matrix ι ι ℂ} {B : Matrix τ τ ℂ}
    (ha : A.rank ≤ k) (hb : B.rank ≤ l) :
    (A ⊗ₖ B).rank ≤ k * l := by
  obtain ⟨U,hu⟩ := factor_gram A k ha
  obtain ⟨V,hv⟩ := factor_gram B l hb
  have hg : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) := by
    simp only [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv]
  rw [← rank_conjTranspose_mul_self, hg, rank_conjTranspose_mul_self]
  simpa only [Fintype.card_prod, Fintype.card_fin] using rank_le_card_height (U ⊗ₖ V)

/-- Each pair of original Kraus labels gives one product branch. -/
theorem rankExact_product {X : σ → Matrix ι ι ℂ} {Y : σ → Matrix τ τ ℂ}
    (hx : RankExact k X X) (hy : RankExact l Y Y) :
    RankExact (k*l) (fun i => X i ⊗ₖ Y i) (fun i => X i ⊗ₖ Y i) := by
  obtain ⟨Φ,hr,hΦ⟩ := hx
  obtain ⟨Ψ,hs,hΨ⟩ := hy
  refine ⟨kronChannel Φ Ψ, ?_, fun i => by rw [kron_apply, hΦ i, hΨ i]⟩
  intro j
  exact weight_tensor_rank (hr (finProdFinEquiv.symm j).1) (hs (finProdFinEquiv.symm j).2)

theorem rankExact_tensor_split (X : σ → Matrix ι ι ℂ) (Y : σ → Matrix τ τ ℂ) :
    RankExact k (fun i => tensorPowerMat (X i ⊗ₖ Y i) n)
      (fun i => tensorPowerMat (X i ⊗ₖ Y i) n) ↔
    RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) n)
      (fun i => tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) n) := by
  rw [rankExact_reindex (weightSplit ι τ n)]
  simp only [weight_tensor_split]

theorem rankExact_tensor_split_aux [Fintype κ] [DecidableEq κ]
    (X : σ → Matrix ι ι ℂ) (Y : σ → Matrix τ τ ℂ) (D : σ → Matrix κ κ ℂ) :
    RankExact k (fun i => tensorPowerMat (X i ⊗ₖ Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i ⊗ₖ Y i) n ⊗ₖ D i) ↔
    RankExact k (fun i => (tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) n) ⊗ₖ D i)
      (fun i => (tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) n) ⊗ₖ D i) := by
  rw [rankExact_reindex ((weightSplit ι τ n).prodCongr (Equiv.refl κ))]
  simp only [weight_tensor_split_aux]

end QuantumCommon
