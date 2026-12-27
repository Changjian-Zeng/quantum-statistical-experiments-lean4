import NcPathMix

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}

structure PathFrame (D U Q : Type) [Fintype D] [DecidableEq D] [Fintype U]
    [DecidableEq U] [Fintype Q] [DecidableEq Q] where
  u : U
  v : Matrix D (U ⊕ Q) ℂ
  col : vᴴ * v = 1
  row : v * vᴴ = 1

theorem PathFrame.rev (f : PathFrame D U Q) : f.vᴴᴴ * f.vᴴ = 1 := by
  rw [conjTranspose_conjTranspose,f.row]

theorem PathFrame.card (f : PathFrame D U Q) :
    Fintype.card (U ⊕ Q) = Fintype.card D :=
  le_antisymm (iso_card f.v f.col) (iso_card f.vᴴ f.rev)

scoped notation "PathDecoder" => (fun {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (m l : ℕ) (f : PathFrame D U Q) =>
  SuperMat m (U ⊕ Q) (Register m l Q) Unit
    (CPMap.toLinearMap (TapeUnit (WideDecode Q m l (PathFrame.u f)))))

scoped notation "PathDown" => (fun {m : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (l : ℕ) (f : PathFrame D U Q) (A : Super m D Unit Unit) =>
  ExtendSlots (RebaseSlot (BMat (Sum.inl : U → U ⊕ Q)))
    (ExtendSlots (RebaseSlot (PathFrame.v f)) A * PathDecoder m l f))

scoped notation "PathEncoder" => (fun {m l : ℕ} {U Q : Type}
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q))) =>
  SuperMat m (U ⊕ Q) Unit (Register m l Q) (CPTPMap.toLinearMap W))

scoped notation "PathUp" => (fun {m l : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (f : PathFrame D U Q)
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
    (C : Super m (U ⊕ Q) (Register m l Q) Unit) =>
  ExtendSlots (RebaseSlot (Matrix.conjTranspose (PathFrame.v f))) (C * PathEncoder W))

theorem path_down_cost (f : PathFrame D U Q) (l : ℕ) (A : Super m D Unit Unit) (hM : 1 ≤ M) :
    Nu M (PathDown l f A) ≤
      Nu (DimCd (Fintype.card D)*(DimCd (Fintype.card D)*M)) A *
        Nu (DimCd (Fintype.card D)*M) (PathDecoder m l f) := by
  have hr := nu_rebase_dim (BMat (Sum.inl : U → U ⊕ Q))
    (bmat_gram Sum.inl_injective) hM (ExtendSlots (RebaseSlot f.v) A * PathDecoder m l f)
  rw [f.card] at hr
  have hm := dim_cd_weight (Fintype.card D) hM
  exact hr.trans ((nu_mul_le hm _ _).trans
    (mul_le_mul_of_nonneg_right (nu_rebase_dim f.v f.col hm _) (nu_nonneg hm _)))

theorem path_up_cost (f : PathFrame D U Q)
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
    (C : Super m (U ⊕ Q) (Register m l Q) Unit) (hM : 1 ≤ M) :
    Nu M (PathUp f W C) ≤
      Nu (DimCd (Fintype.card D)*M) C * Nu (DimCd (Fintype.card D)*M) (PathEncoder W) :=
  (nu_rebase f.vᴴ f.rev hM (C * PathEncoder W)).trans
    (nu_mul_le (dim_cd_weight _ hM) _ _)

end NoncommutingTargetRates
