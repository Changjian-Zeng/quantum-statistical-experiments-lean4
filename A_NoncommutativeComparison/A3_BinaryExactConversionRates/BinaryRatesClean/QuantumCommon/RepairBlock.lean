import QuantumCommon.Reuse
import QuantumCommon.FlagRepair
import QuantumCommon.FlagExtract

/-! A true ordinary channel using one extra copy to supply a classical flag.
The flag is consumed, and the side-information row is never revealed. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker MatrixOrder ComplexOrder
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def wordPair (ι κ : Type) (m : ℕ) :
    ((Fin m → ι) × (Fin m → κ)) ≃ (Fin m → ι × κ) where
  toFun x j := (x.1 j, x.2 j)
  invFun w := (fun j => (w j).1, fun j => (w j).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem word_pair_eq (X : Matrix ι ι ℂ) (Z : Matrix κ κ ℂ) (m : ℕ) :
    (tensorPowerMat (X ⊗ₖ Z) m).submatrix (wordPair ι κ m) (wordPair ι κ m) =
      tensorPowerMat X m ⊗ₖ tensorPowerMat Z m := by
  ext x y
  simp [wordPair,tensorPowerMat_apply,kroneckerMap_apply,Finset.prod_mul_distrib]

theorem single_copy_out (X : τ → Matrix ι ι ℂ) :
    Exact (fun i => tensorPowerMat (X i) 1) X := by
  let e : (Fin 1 → ι) ≃ ι := Equiv.funUnique _ _
  refine ⟨relabel e (Equiv.refl _) (CPTPMap.id ι), fun i => ?_⟩
  have he : tensorPowerMat (X i) 1 = (X i).submatrix e e := by
    ext u v
    rw [tensorPowerMat_apply,Fintype.prod_unique]
    rfl
  dsimp only
  rw [he,relabel_apply,CPTPMap.id_apply]
  rfl

theorem supply_extra {X Y : τ → Matrix ι ι ℂ} {Z : τ → Matrix κ κ ℂ} (m : ℕ)
    (repair : Exact (fun i => X i ⊗ₖ Z i) Y)
    (extra : Exact X (fun i => tensorPowerMat (Z i) m)) :
    plainBlocks X Y (m+1) m := by
  obtain ⟨Φ,hΦ⟩ := exact_kron (exact_id (fun i => tensorPowerMat (X i) m))
    (exact_trans (single_copy_out X) extra)
  obtain ⟨Ψ,hΨ⟩ := exact_power repair m
  apply exact_trans (Y := fun i => tensorPowerMat (X i) m ⊗ₖ tensorPowerMat (Z i) m)
  · refine ⟨relabel (splitWord ι m 1) (Equiv.refl _) Φ, fun i => ?_⟩
    dsimp only at hΦ ⊢
    rw [tensor_split,relabel_apply,hΦ i]
    rfl
  · refine ⟨relabel (wordPair ι κ m) (Equiv.refl _) Ψ, fun i => ?_⟩
    dsimp only at hΨ ⊢
    rw [← word_pair_eq,relabel_apply,hΨ i]
    rfl

theorem flagged_block (B A E : Matrix ι ι ℂ) (c p e : ℝ) (m : ℕ)
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hc : 1 < c) (hdom : LoewnerLE A ((c : ℂ) • B))
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (hA : (E*A).trace = 0) (hB : (E*B).trace = (p:ℂ))
    (hp : 0 < p) (hp' : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (threshold : 1 - (1-e)*p ≤ (1-repairDelta c e)^m) :
    plainBlocks ![repairPerturb B A e,A] ![B,A] (m+1) m := by
  have hδ := repairDelta_range c e hc he
  have hε : 0 ≤ (1-e)*p := mul_nonneg (sub_nonneg.mpr he') hp.le
  have hε' : (1-e)*p ≤ 1 := by nlinarith
  apply supply_extra (Z := flagSingle (repairDelta c e)) m
    (flag_repair B A c e hb ha hc hdom he he')
  exact exact_trans (extract_flag B A E p e hb ha hE hEc hA hB hp hp' he he')
    ((flag_single_to_words hε hε' hδ.1 hδ.2.le m).mpr threshold)

end QuantumCommon
