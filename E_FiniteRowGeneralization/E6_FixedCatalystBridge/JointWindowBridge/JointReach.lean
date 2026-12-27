import JointCycle
import JointExtent

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder
variable {h d f q p n m b : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {A : Fin h → Space b}

theorem faithful_admissible (a : Fin h) (ha : ∀ i, IsFaithfulState (A i)) :
    Admissible A := by
  refine ⟨fun i => (ha i).isQuantumState,Or.inl ⟨(A a).diag,?_,fun i => ?_⟩⟩
  · intro hz
    have ht := (ha a).2
    rw [Matrix.trace,hz] at ht
    simp at ht
  · obtain ⟨M,hM⟩ := (ha i).1.isUnit.exists_right_inv
    refine ⟨M *ᵥ (A a).diag,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,hM,one_mulVec]

private def packRegister (d n q : ℕ) : (Fin q → Word d n) ≃ Word d (q*n) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i,j))
  left_inv x := by funext i j; simp
  right_inv x := funext fun i => congrArg x (finProdFinEquiv.apply_symm_apply i)

private theorem pack_register_power (M : Space d) (n q : ℕ) :
    (tensorPowerMat M (q*n)).submatrix (packRegister d n q) (packRegister d n q) =
      tensorPowerMat (tensorPowerMat M n) q := by
  ext x y
  rw [submatrix_apply,tensorPowerMat_apply,← finProdFinEquiv.prod_comp,
    Fintype.prod_prod_type]
  simp only [packRegister,Equiv.coe_fn_mk,Equiv.symm_apply_apply,tensorPowerMat_apply]

theorem repeated_delivery (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (F : Exact (copies X q) (copies Y p)) (lo : q*m ≤ p*n) :
    Exact (fun i => tensorPowerMat (copies X n i) q)
      (fun i => tensorPowerMat (copies Y m i) q) := by
  obtain ⟨Φ,hΦ⟩ := repeat_exact hx F n
  obtain ⟨Ψ,hΨ⟩ := drop hy lo
  have he : Exact (copies X (q*n)) (copies Y (q*m)) :=
    ⟨Ψ.comp Φ,fun i => by rw [CPTPMap.comp_apply,hΦ,hΨ]⟩
  have hr := (common_relabel_iff (packRegister d n q) (packRegister f m q)
    (copies X (q*n)) (copies Y (q*m))).mp he
  simp only [copies,pack_register_power] at hr
  exact hr

theorem reachable_register (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hq : 0 < q) (F : Exact (copies X q) (copies Y p)) (lo : q*m ≤ p*n) :
    ∃ b, ∃ A : Fin h → Space b, (∀ i, IsFaithfulState (A i)) ∧ ∃ k, WithRegister X Y A n m k := by
  obtain ⟨b,A,ha,Φ,hΦ⟩ := faithful_cycle (fun i => tensorPowerMat_isFaithfulState (hx i) n)
    (fun i => tensorPowerMat_isFaithfulState (hy i) m) hq (repeated_delivery hx hy F lo)
  exact ⟨b,A,ha,Fintype.card (Word f m × Fin b) + 1,Nat.succ_pos _,
    Φ,fun j => (rank_le_card_height _).trans (Nat.le_succ _),hΦ⟩

end LieMemory
