import DcStepIterate

namespace DirectionalCalibration
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped Kronecker
variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem calibration_join (X : T → Sq I) (V Y : T → Sq J) (a b k l : ℕ)
    (ha : Exact (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) k)
      (fun i => tensorPowerMat (Y i) k))
    (hb : Exact (fun i => tensorPowerMat (X i) b ⊗ₖ tensorPowerMat (V i) l)
      (fun i => tensorPowerMat (Y i) l)) :
    Exact (fun i => tensorPowerMat (X i) (a+b) ⊗ₖ tensorPowerMat (V i) (k+l))
      (fun i => tensorPowerMat (Y i) (k+l)) := by
  let e := ((splitWord I a b).prodCongr (splitWord J k l)).trans
    (Equiv.prodProdProdComm _ _ _ _)
  obtain ⟨Φ,hΦ⟩ := exact_kron ha hb
  refine ⟨relabel e (splitWord J k l) Φ,fun i => ?_⟩
  have he : tensorPowerMat (X i) (a+b) ⊗ₖ tensorPowerMat (V i) (k+l) =
      ((tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) k) ⊗ₖ
      (tensorPowerMat (X i) b ⊗ₖ tensorPowerMat (V i) l)).submatrix e e := by
    rw [tensor_split,tensor_split (V i)]
    ext x y
    simp [e,kroneckerMap_apply,mul_mul_mul_comm]
  dsimp only at hΦ ⊢
  rw [he,relabel_apply,hΦ,tensor_split]

theorem calibration_batch (X : T → Sq I) (V Y : T → Sq J) (b N : ℕ) (hN : 0 < N)
    (h : ∀ l ≤ N, Exact (fun i => tensorPowerMat (X i) b ⊗ₖ tensorPowerMat (V i) l)
      (fun i => tensorPowerMat (Y i) l)) (k : ℕ) :
    ∃ a ≤ b * (k/N+1), Exact (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) k)
      (fun i => tensorPowerMat (Y i) k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ N
    · exact ⟨b,Nat.le_mul_of_pos_right b (Nat.succ_pos _),h k hk⟩
    obtain ⟨a,ha,ht⟩ := ih (k-N) (by omega)
    have he : k-N+N = k := Nat.sub_add_cancel (by omega)
    refine ⟨a+b,?_,?_⟩
    · have hd : k/N = (k-N)/N + 1 := by
        rw [← Nat.add_div_right _ hN, he]
      rw [hd, Nat.mul_succ]
      exact Nat.add_le_add_right ha _
    · have hj := calibration_join X V Y a b (k-N) N ht (h N le_rfl)
      rwa [he] at hj

end DirectionalCalibration
