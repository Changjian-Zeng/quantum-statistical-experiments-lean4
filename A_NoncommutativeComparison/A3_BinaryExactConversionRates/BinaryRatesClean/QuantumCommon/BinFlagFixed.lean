import QuantumCommon.BinFlag
import QuantumCommon.BinChannel

/-! The repair acts on the joint output. The auxiliary factor is returned
as the specified independent state in each row. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1500000

def binFlagSplit (I L : Type) (n j : ℕ) :
    ((Fin (n+j) → I) × L) ≃ (((Fin n → I) × L) × (Fin j → I)) :=
  ((splitWord I n j).prodCongr (Equiv.refl L)).trans
    ⟨fun p => ((p.1.1,p.2),p.1.2), fun p => ((p.1.1,p.2),p.1.2),
      fun _ => rfl, fun _ => rfl⟩

theorem binFlagSplit_eq {I L : Type} (n j : ℕ) (X : Sq I) (C : Sq L) :
    tensorPowerMat X (n+j) ⊗ₖ C =
    ((tensorPowerMat X n ⊗ₖ C) ⊗ₖ tensorPowerMat X j).submatrix
      (binFlagSplit I L n j) (binFlagSplit I L n j) := by
  rw [tensor_split]
  ext a b : 1
  simp only [submatrix_apply, kroneckerMap_apply, binFlagSplit, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.prodCongr_apply]
  exact mul_right_comm _ _ _

variable {I G L : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem binFlag_state (n : ℕ) {X : Sq I} {C : Sq L} (hx : IsQuantumState X)
    (hc : IsQuantumState C) : IsQuantumState (tensorPowerMat X n ⊗ₖ C) := by
  have h := tensorPowerMat_isQuantumState hx n
  exact ⟨h.1.kronecker hc.1, by rw [trace_kronecker, h.2, hc.2, one_mul]⟩

variable {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {C : Fin 2 → Sq L}
    {E : Sq I} {q c : ℝ}

/-- One weak channel acts on the whole initial block and the original
auxiliary. The j fresh copies are consumed only by the flag. -/
theorem binFlag_fixed (n m j : ℕ)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hC : ∀ i, IsQuantumState (C i))
    (he : BinaryEffect E) (heZ : (E*X 1).trace = 0) (heX : (E*X 0).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hc : 1 ≤ c) (hj : q^j ≤ 1/c)
    (T : CPTPMap ((Fin n → I) × L) ((Fin m → G) × L))
    (hz : T.apply (tensorPowerMat (X 1) n ⊗ₖ C 1) = tensorPowerMat (Y 1) m ⊗ₖ C 1)
    (hdom : LoewnerLE (T.apply (tensorPowerMat (X 0) n ⊗ₖ C 0))
      ((c:ℂ) • (tensorPowerMat (Y 0) m ⊗ₖ C 0))) :
    fixedBlocks X Y C (n+j) m := by
  let U := fun i => tensorPowerMat (X i) n ⊗ₖ C i
  let D := fun i => tensorPowerMat (Y i) m ⊗ₖ C i
  have weak : Exact U ![T.apply (U 0), D 1] := by
    refine ⟨T, fun i => ?_⟩
    fin_cases i
    · rfl
    · exact hz
  have ha : IsQuantumState (T.apply (U 0)) := by
    have hs := binFlag_state n (hx 0) (hC 0)
    exact ⟨T.apply_posSemidef hs.1, (T.apply_trace _).trans hs.2⟩
  obtain ⟨Φ,hΦ⟩ := binFlag_apply j (hx 0) (hx 1) he heZ heX hq hu hc hj ha
    (binFlag_state m (hy 0) (hC 0)) hdom weak
  refine ⟨relabel (binFlagSplit I L n j) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only
  rw [binFlagSplit_eq]
  fin_cases i
  · rw [relabel_apply]
    exact hΦ 0
  · rw [relabel_apply]
    exact hΦ 1

/-- A contraction on the joint space supplies both rows of the weak
channel. Its prescribed action may include an entire matrix algebra. -/
theorem binFlag_channel {W : Type} [Fintype W] [DecidableEq W] (n m j : ℕ)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hC : ∀ i, IsQuantumState (C i))
    (he : BinaryEffect E) (heZ : (E*X 1).trace = 0) (heX : (E*X 0).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hc : 1 ≤ c) (hj : q^j ≤ 1/c)
    {J : Matrix ((Fin n → I) × L) W ℂ} {V : Matrix ((Fin m → G) × L) W ℂ}
    {K : Matrix ((Fin m → G) × L) ((Fin n → I) × L) ℂ} (D : Sq W)
    (hs : tensorPowerMat (X 1) n ⊗ₖ C 1 = J * D * Jᴴ)
    (ht : tensorPowerMat (Y 1) m ⊗ₖ C 1 = V * D * Vᴴ)
    (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1) (hk : K * J = V)
    (hK : (1 - K * Kᴴ).PosSemidef)
    (hdom : ((c:ℂ) • (tensorPowerMat (Y 0) m ⊗ₖ C 0) -
      K * (tensorPowerMat (X 0) n ⊗ₖ C 0) * Kᴴ).PosSemidef) :
    fixedBlocks X Y C (n+j) m := by
  obtain ⟨T,hT,hb⟩ := binChannel_complete (binFlag_state n (hx 0) (hC 0))
    (binFlag_state m (hy 0) (hC 0)) hc hJ hV hk hK hdom
  exact binFlag_fixed n m j hx hy hC he heZ heX hq hu hc hj T (by rw [hs, ht, hT]) hb

end QuantumCommon
