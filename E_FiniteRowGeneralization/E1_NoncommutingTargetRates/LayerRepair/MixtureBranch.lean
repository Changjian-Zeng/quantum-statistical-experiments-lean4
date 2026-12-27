import OrbitConversion

/-! The complementary channel to the branch replacing every output position. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem branch_expand (M P : Sq I) (C D : Sq J) :
    ((M-P) ⊗ₖ (C+D)) + (P ⊗ₖ C) = (M ⊗ₖ (C+D)) - (P ⊗ₖ D) := by
  ext x y : 1
  simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
  ring

/-- Either the prefix already retained a site or the last site is the first retained one. -/
private theorem branch_remainder {X : ι → Sq I} {V B : ι → Sq J}
    (hv : Exact X V) (hb : Exact X B) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    {k : ℕ} (hk : 0 < k) :
    RowEmission X k (fun i => tensorPowerMat ((1-a) • V i + a • B i) k -
      tensorPowerMat (a • B i) k) := by
  have left : RowEmission X 1 (fun i => tensorPowerMat ((1-a) • V i) 1) := by
    refine ((RowEmission.of_exact (exact_power hv 1)).scale
      (pow_nonneg (sub_nonneg.mpr ha.2.le) 1)).congr ?_
    exact fun i => (RowEmission.power_scale _ _ _).symm
  have right (n : ℕ) : RowEmission X n (fun i => tensorPowerMat (a • B i) n) := by
    refine ((RowEmission.of_exact (exact_power hb n)).scale (pow_nonneg ha.1.le n)).congr ?_
    exact fun i => (RowEmission.power_scale _ _ _).symm
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine left.congr ?_
    intro i
    rw [RowEmission.power_one_sum,add_sub_cancel_right]
  | succ n _ ih =>
    have f := (ih.kron (left.add (right 1))).add ((right n).kron left)
    refine (f.rearrange (splitWord J n 1)).congr ?_
    intro i
    rw [branch_expand,tensor_split ((1-a) • V i + a • B i) n 1,
      tensor_split (a • B i) n 1,RowEmission.power_one_sum]
    rfl

private def branchWord (J : Type) (k : ℕ) :
    ((Fin k → J) × (Fin k → J)) ≃ (Fin k → J × J) where
  toFun x i := (x.1 i,x.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype J] [DecidableEq J] in
private theorem branch_word_power (A B : Sq J) (k : ℕ) :
    tensorPowerMat A k ⊗ₖ tensorPowerMat B k =
      (tensorPowerMat (A ⊗ₖ B) k).submatrix (branchWord J k) (branchWord J k) := by
  ext x y : 1
  simp only [submatrix_apply, kroneckerMap_apply, tensorPowerMat_apply, Finset.prod_mul_distrib]
  rfl

/-- The branch complementary to all replacements is itself one physical channel.
Its normalizing weight is the same for every row. -/
theorem mixture_branch {V B : ι → Sq J} (hv : ∀ i, IsQuantumState (V i))
    (hb : ∀ i, IsQuantumState (B i)) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) {k : ℕ}
    (hk : 0 < k) :
    ∃ Φ : CPTPMap ((Fin k → J) × (Fin k → J)) (Fin k → J), ∀ i,
      (1-a^k) • Φ.apply (tensorPowerMat (V i) k ⊗ₖ tensorPowerMat (B i) k) +
        a^k • tensorPowerMat (B i) k = tensorPowerMat ((1-a) • V i + a • B i) k := by
  obtain ⟨c,_,Φ,f⟩ := branch_remainder (exact_drop V B (fun i => (hb i).2))
    (mean_drop_left V B (fun i => (hv i).2)) ha hk
  refine ⟨relabel (branchWord J k) (Equiv.refl _) Φ, fun i => ?_⟩
  have h := f i
  dsimp only at h
  rw [RowEmission.power_scale] at h
  have hm : ((1-a) • V i + a • B i).trace = 1 := by
    rw [trace_add, trace_smul, trace_smul, (hv i).2, (hb i).2,
      ← add_smul,sub_add_cancel,one_smul]
  have ht := congrArg Matrix.trace h
  rw [trace_smul, Φ.apply_trace, tensorPowerMat_trace, trace_kronecker, (hv i).2,
    (hb i).2, trace_sub, trace_smul, tensorPowerMat_trace, hm, tensorPowerMat_trace,
    (hb i).2] at ht
  have hc : c = 1-a^k := by
    apply Complex.ofReal_injective
    simpa [Complex.real_smul] using ht
  rw [branch_word_power, relabel_apply, ← hc]
  exact eq_sub_iff_add_eq.mp h

end QuantumCommon
