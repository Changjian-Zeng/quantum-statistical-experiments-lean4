import QuantumCommon.OrbitProduct
import QuantumCommon.OrbitBasis

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {σ τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {k n : ℕ}

/-- A fixed invertible auxiliary cannot lower the memory threshold.
No spectral separation between the registers is required. -/
theorem qubit_product_rank_lower (X : σ → Matrix (Fin 2) (Fin 2) ℂ)
    (D : σ → Matrix τ τ ℂ) (a b : σ)
    (ha : (X a).PosDef) (hb : (X b).PosSemidef) (hne : X a * X b ≠ X b * X a)
    (hda : (D a).PosDef) (hdb : (D b).PosDef)
    (h : RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) : n+1 ≤ k := by
  obtain ⟨p,U,hv,hd,h1,hl,h01,hcol⟩ := orbit_nonzero_entries ha hb hne
  obtain ⟨d,V,hV,haV,hpos,hbV⟩ := orbit_aux_diag hda hdb
  let W := tensorPowerMat U n
  have hW : Wᴴ * W = 1 := by
    unfold W
    rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,hv,tensorPowerMat_one]
  let Y := fun i => tensorPowerMat (Uᴴ * X i * U) n
  let F := fun i => Vᴴ * D i * V
  have hY : RankExact k (fun i => Y i ⊗ₖ F i) (fun i => Y i ⊗ₖ F i) := by
    simpa only [Y,F,W,tensorPowerMat_conjTranspose,tensorPowerMat_mul] using
      rankExact_prod_unitary (fun i => tensorPowerMat (X i) n) D W V hW hV h
  have inj {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℂ)
      (hz : Zᴴ * Z = 1) : Function.Injective Z.mulVec := by
    intro x y he
    simpa only [mulVec_mulVec,hz,one_mulVec] using congrArg (fun z => Zᴴ *ᵥ z) he
  have hpa : (Y a).PosDef := tensorPowerMat_posDef (ha.conjTranspose_mul_mul_same (inj U hv)) n
  have hfa : (F a).PosDef := hda.conjTranspose_mul_mul_same (inj V hV)
  obtain ⟨_,L,hu,hr,hc⟩ := rankExact_prod_orbit Y F a hpa hfa hY
  have hdiag : (diagonal fun i => (d i : ℂ)).PosDef := by rw [← haV]; exact hfa
  apply qubit_orbit_prod_lower h1 hl _ h01 hcol hpos _ hbV hdiag L hu hr
  intro j t
  simpa only [Y,F,hd,haV] using hc j b t

end QuantumCommon
