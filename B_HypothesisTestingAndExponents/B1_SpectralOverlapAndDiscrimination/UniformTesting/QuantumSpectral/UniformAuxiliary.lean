import QuantumSpectral.UniformCofinal
import QuantumSpectral.TensorConcat

/-! Regrouping independent auxiliary factors, and compressing a test with
respect to an arbitrary density matrix on the auxiliary space. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology
variable {m k n : ℕ}

private def unpairWord (m k n : ℕ) :
    (Fin n → Fin (m*k)) ≃ ((Fin n → Fin m) × (Fin n → Fin k)) where
  toFun x := (fun i => (finProdFinEquiv.symm (x i)).1,fun i => (finProdFinEquiv.symm (x i)).2)
  invFun p i := finProdFinEquiv (p.1 i,p.2 i)
  left_inv x := by funext i; exact finProdFinEquiv.apply_symm_apply _
  right_inv p := by simp

def auxiliary_index (m k n : ℕ) : Fin ((m*k)^n) ≃ Fin (m^n*k^n) :=
  (tupleEquivPow (m*k) n).trans ((unpairWord m k n).trans
    (((tupleEquivPow m n).symm.prodCongr (tupleEquivPow k n).symm).trans finProdFinEquiv))

theorem auxiliary_regroup (X : Space m) (A : Space k) (n : ℕ) :
    matTensorPow (matTensor X A) n =
      (matTensor (matTensorPow X n) (matTensorPow A n)).submatrix
        (auxiliary_index m k n) (auxiliary_index m k n) := by
  ext i j
  obtain ⟨x,rfl⟩ := (tupleEquivPow (m*k) n).symm.surjective i
  obtain ⟨y,rfl⟩ := (tupleEquivPow (m*k) n).symm.surjective j
  simp only [submatrix_apply,matTensor_apply,auxiliary_index,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,unpairWord,
    Equiv.coe_fn_mk,Prod.map,matTensorPow_apply_tuple,Finset.prod_mul_distrib]

private def rowSum (m k : ℕ) (E : Space (m*k)) : Space m :=
  ∑ a : Fin k, E.submatrix (fun i => finProdFinEquiv (i,a)) (fun i => finProdFinEquiv (i,a))

private theorem rowSum_trace (X : Space m) (E : Space (m*k)) :
    (X * rowSum m k E).trace = (matTensor X (1 : Space k) * E).trace := by
  rw [rowSum,Matrix.mul_sum,Matrix.trace_sum]
  simp only [trace,diag_apply, Matrix.mul_apply,submatrix_apply]
  conv_rhs => rw [← (finProdFinEquiv (m := m) (n := k)).sum_comp,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← (finProdFinEquiv (m := m) (n := k)).sum_comp,Fintype.sum_prod_type]
  simp [matTensor_apply,Matrix.one_apply]

private theorem rowSum_unital (C : Space k) (tr : (Cᴴ*C).trace = 1) :
    rowSum m k (matTensor (1 : Space m) C * 1 * (matTensor (1 : Space m) C)ᴴ) = 1 := by
  rw [Matrix.mul_one,matTensor_conjTranspose,matTensor_mul,conjTranspose_one,Matrix.one_mul]
  rw [trace_mul_comm] at tr
  ext i j
  simp only [rowSum,Matrix.sum_apply,submatrix_apply,matTensor_apply,Matrix.one_apply,
    Equiv.symm_apply_apply,← Finset.mul_sum]
  change (if i=j then (1:ℂ) else 0) * (C*Cᴴ).trace = _
  rw [tr,mul_one]

theorem auxiliary_compress (A : Space k) (ha : A.PosSemidef) (ta : A.trace = 1)
    (T : Space (m*k)) (ht : Eff T) :
    ∃ E : Space m, Eff E ∧ ∀ X : Space m,
      (X * E).trace = (matTensor X A * T).trace := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  subst A
  let W := matTensor (1 : Space m) C
  have pos (M : Space (m*k)) (hm : M.PosSemidef) : (rowSum m k (W*M*Wᴴ)).PosSemidef :=
    Matrix.posSemidef_sum _ (fun _ _ => (hm.mul_mul_conjTranspose_same W).submatrix _)
  refine ⟨rowSum m k (W*T*Wᴴ),⟨pos T ht.1,?_⟩,fun X => ?_⟩
  · have h := pos (1-T) ht.2
    rw [Matrix.mul_sub, Matrix.sub_mul] at h
    have e : rowSum m k (W*1*Wᴴ - W*T*Wᴴ) =
        rowSum m k (W*1*Wᴴ) - rowSum m k (W*T*Wᴴ) := by
      ext i j
      simp only [rowSum,Matrix.sum_apply,submatrix_apply,Matrix.sub_apply,Finset.sum_sub_distrib]
    rwa [e,show rowSum m k (W*1*Wᴴ) = 1 from rowSum_unital C ta] at h
  rw [rowSum_trace,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ Wᴴ,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [W,matTensor_conjTranspose,matTensor_mul,conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one]

theorem auxiliary_relabel {a b : ℕ} (e : Fin a ≃ Fin b) {T : Space b} (ht : Eff T) :
    Eff (T.submatrix e e) := by
  refine ⟨ht.1.submatrix _,?_⟩
  have h : (1 - T).submatrix e e = 1 - T.submatrix e e := by
    ext i j
    simp [Matrix.one_apply]
  rw [← h]
  exact ht.2.submatrix _

theorem auxiliary_up (E : Space (m^n)) (he : Eff E) (k : ℕ) :
    ∃ T : Space ((m*k)^n), Eff T ∧ ∀ X : Space m, ∀ A : Space k, A.trace = 1 →
      (matTensorPow (matTensor X A) n * T).trace = (matTensorPow X n * E).trace := by
  let U := matTensor E (1 : Space (k^n))
  have h : Eff U := by
    refine ⟨tensor_pair_positive he.1 PosSemidef.one,?_⟩
    have l : 1 - U = matTensor (1-E) (1 : Space (k^n)) := by
      refine sub_eq_iff_eq_add.mpr ?_
      unfold U
      rw [← matTensor_add_left,sub_add_cancel,matTensor_one]
    rw [l]
    exact tensor_pair_positive he.2 PosSemidef.one
  let e := auxiliary_index m k n
  have tr (M : Space (m^n*k^n)) : (M.submatrix e e).trace = M.trace :=
    Equiv.sum_comp e (fun i => M i i)
  refine ⟨_,auxiliary_relabel e h,fun X A ha => ?_⟩
  rw [auxiliary_regroup,submatrix_mul_equiv,tr]
  unfold U
  rw [matTensor_mul,matTensor_trace,Matrix.mul_one,matTensorPow_trace,ha,one_pow,mul_one]

theorem auxiliary_down (A : Space k) (ha : A.PosSemidef) (ta : A.trace = 1)
    (T : Space ((m*k)^n)) (ht : Eff T) :
    ∃ E : Space (m^n), Eff E ∧ ∀ X : Space m,
      (matTensorPow (matTensor X A) n * T).trace = (matTensorPow X n * E).trace := by
  let e := auxiliary_index m k n
  have tr (M : Space (m^n*k^n)) : (M.submatrix e e).trace = M.trace :=
    Equiv.sum_comp e (fun i => M i i)
  have h : (matTensorPow A n).trace = 1 := by rw [matTensorPow_trace,ta,one_pow]
  obtain ⟨E,he,f⟩ := auxiliary_compress (matTensorPow A n) (tensor_positive ha n) h _
    (auxiliary_relabel e.symm ht)
  refine ⟨E,he,fun X => ?_⟩
  rw [f,← tr,auxiliary_regroup]
  have u (M N : Space (m^n*k^n)) : M.submatrix e e * N.submatrix e e = (M*N).submatrix e e := by
    rw [submatrix_mul_equiv]
  rw [← u]
  have s : (T.submatrix e.symm e.symm).submatrix e e = T := by ext i j; simp
  rw [s]

end QuantumSpectral

#print axioms QuantumSpectral.auxiliary_index
#print axioms QuantumSpectral.auxiliary_regroup
#print axioms QuantumSpectral.auxiliary_compress
#print axioms QuantumSpectral.auxiliary_relabel
#print axioms QuantumSpectral.auxiliary_up
#print axioms QuantumSpectral.auxiliary_down
