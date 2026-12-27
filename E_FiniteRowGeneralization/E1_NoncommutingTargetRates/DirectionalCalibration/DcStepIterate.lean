import DcStepChannel

namespace DirectionalCalibration
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped Kronecker
variable {Q J T : Type} [Fintype Q] [DecidableEq Q] [Fintype J] [DecidableEq J]

theorem transfer_head (E G : T → Sq Q) (V Y : T → Sq J) (n : ℕ)
    (h : Exact (fun i => E i ⊗ₖ V i) (fun i => G i ⊗ₖ Y i)) :
    Exact (fun i => E i ⊗ₖ tensorPowerMat (V i) (n+1))
      (fun i => Y i ⊗ₖ (G i ⊗ₖ tensorPowerMat (V i) n)) := by
  obtain ⟨Φ,hΦ⟩ := exact_kron (exact_trans h (factor_swap G Y))
    (exact_id (fun i => tensorPowerMat (V i) n))
  let e := ((Equiv.refl Q).prodCongr (stepWord J n)).trans
    (Equiv.prodAssoc Q J (Fin n → J)).symm
  let f := (Equiv.prodAssoc J Q (Fin n → J)).symm
  refine ⟨relabel e f Φ,fun i => ?_⟩
  have eq : E i ⊗ₖ tensorPowerMat (V i) (n+1) =
      ((E i ⊗ₖ V i) ⊗ₖ tensorPowerMat (V i) n).submatrix e e := by
    rw [step_tensor]
    ext x y
    simp [e,kroneckerMap_apply,mul_assoc]
  dsimp only at hΦ ⊢
  rw [eq,relabel_apply,hΦ]
  ext x y
  simp [f,kroneckerMap_apply,mul_assoc]

theorem calibration_iterate (E : ℕ → T → Sq Q) (V Y : T → Sq J) (k : ℕ)
    (he : ∀ i, IsQuantumState (E k i))
    (h : ∀ j < k, Exact (fun i => E j i ⊗ₖ V i) (fun i => E (j+1) i ⊗ₖ Y i)) :
    Exact (fun i => E 0 i ⊗ₖ tensorPowerMat (V i) k) (fun i => tensorPowerMat (Y i) k) := by
  induction k generalizing E with
  | zero =>
    have hz : (fun i => tensorPowerMat (Y i) 0) = (fun i => tensorPowerMat (V i) 0) := by
      funext i
      ext x y
      simp [tensorPowerMat_apply]
    rw [hz]
    exact exact_trans (factor_swap _ _) (exact_drop _ (E 0) fun i => (he i).2)
  | succ n ih =>
    have ht := ih (fun j => E (j+1)) he (fun j hj => h (j+1) (Nat.succ_lt_succ hj))
    obtain ⟨Φ,hΦ⟩ := exact_trans (transfer_head (E 0) (E 1) V Y n (h 0 (Nat.succ_pos n)))
      (exact_kron (exact_id Y) ht)
    simp_rw [step_tensor (Y _)]
    exact (common_relabel_iff (Equiv.refl _) (stepWord J n)
      (fun i => E 0 i ⊗ₖ tensorPowerMat (V i) (n+1))
      (fun i => Y i ⊗ₖ tensorPowerMat (Y i) n)).mp ⟨Φ,hΦ⟩

end DirectionalCalibration
