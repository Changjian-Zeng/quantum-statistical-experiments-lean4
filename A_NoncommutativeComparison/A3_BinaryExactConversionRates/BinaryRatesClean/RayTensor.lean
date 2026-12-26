import RayProduct

noncomputable section
namespace RayForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid CongruentForms
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 950000

variable {L D : Type} [Fintype D] [DecidableEq D]
    [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem radius_reindex (h : Ordinary c g) {X Y : Packet L} (e : X.D ≃ Y.D)
    (he : ∀ i, (Y.val i).submatrix e e = X.val i) :
    symRadius c g X = symRadius c g Y := by
  refine radius_unitary h X Y (permute e)ᴴ
    (by rw [conjTranspose_conjTranspose,permute_coiso])
    (by rw [conjTranspose_conjTranspose,permute_iso]) fun i => ?_
  rw [← he,← permute_sandwich,← Matrix.mul_assoc,← Matrix.mul_assoc,
    permute_iso,Matrix.one_mul]

theorem radius_tensor (h : Ordinary c g) (Y : Packet L) (n : ℕ) :
    symRadius c g (Y.tensor n) = symRadius c g Y ^ n := by
  induction n with
  | zero =>
    let e := Equiv.ofUnique (Fin 0 → Y.D) Unit
    rw [pow_zero,← radius_unit h]
    refine radius_reindex h e fun i => ?_
    change (1 : Sq Unit).submatrix e e = tensorPowerMat (Y.val i) 0
    rw [submatrix_one_equiv,tensor_zero]
  | succ n ih =>
    have a : symRadius c g (Y.tensor (n+1)) = symRadius c g (Y.prod (Y.tensor n)) :=
      radius_reindex h (splitFirst Y.D n) (fun i => (split_tensor (Y.val i) n).symm)
    rw [a,prod_radius h,ih,pow_succ']

theorem ray_inverse {A : Sq D} (ha : A.PosDef) (n : ℕ) :
    (tensorPowerMat A n)⁻¹ = tensorPowerMat A⁻¹ n := by
  apply Matrix.inv_eq_right_inv
  rw [tensorPowerMat_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    tensorPowerMat_one]

theorem column_order {A : Sq D} (ha : A.PosDef) (n : ℕ) :
    symColumn D n * symAct A n * (symColumn D n)ᴴ ≤ tensorPowerMat A n := by
  refine compression_le (symAct_posDef ha n).posSemidef
    (tensorPowerMat_posDef ha n).posSemidef (sym_iso D n) (symAct_tensor A n).symm ?_
  rw [tensorPowerMat_mul,symAct_mul,symAct_tensor]

end RayForms
#print axioms RayForms.radius_reindex
#print axioms RayForms.radius_tensor
#print axioms RayForms.ray_inverse
#print axioms RayForms.column_order