import NcResetFloor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q I O R : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

variable [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] {γ : ℝ}

theorem reset_half (T : Sq (Space m (U ⊕ Q) R) →ₗ[ℂ] Sq (Space m (U ⊕ Q) Unit))
    (Z : Sq (Space m (U ⊕ Q) Unit)) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ht : ∀ A, (T A).trace = A.trace)
    (hl : (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤ choiOnPairs T)
    (hz : ManySpace m Unit (FloorP U Q) * Z = Z) (hza : Zᴴ = Z) (htr : Z.trace = 0)
    (hn : ‖Z‖ ≤ (1/2:ℝ)*(γ / Fintype.card U)^m) :
    QCert.channel (T + ResetTrace (Space m (U ⊕ Q) R) Z) := by
  refine reset_absorb T _ _ Z ht (reset_half_lower T hg hg' hl) ?_ ?_ hz hza htr hn
  · rw [many_space_mul,floor_p_idem]
  · exact floor_scale_star (FloorP U Q) m Unit |>.trans (by rw [floor_p_adj])

theorem reset_support_unit :
    ManySupport m U Q R Unit *
        ((1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ ManySpace m Unit (FloorP U Q)) =
      (1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ ManySpace m Unit (FloorP U Q) := by
  let e := floorPair m (U ⊕ Q) R
  apply submatrix_injective e.surjective e.surjective
  refine (submatrix_mul _ _ e e e e.bijective).trans ?_
  unfold e
  rw [many_unit_pair,reset_floor_shuffle]
  dsimp only
  rw [← mul_kronecker_mul,tensorPowerMat_mul,floor_kh,Matrix.one_mul]
  exact reset_floor_shuffle.symm

theorem reset_support (Z : Sq (Space m (U ⊕ Q) Unit))
    (hz : ManySpace m Unit (FloorP U Q) * Z = Z) :
    ManySupport m U Q R Unit * choiOnPairs (ResetTrace (Space m (U ⊕ Q) R) Z) =
      choiOnPairs (ResetTrace (Space m (U ⊕ Q) R) Z) := by
  rw [reset_choi]
  have hh : ((1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ ManySpace m Unit (FloorP U Q)) *
      ((1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ Z) = (1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ Z := by
    rw [← mul_kronecker_mul,Matrix.one_mul,hz]
  conv_lhs => rw [← hh,← Matrix.mul_assoc,reset_support_unit,hh]

theorem reset_sum_support (T : Sq (Space m (U ⊕ Q) R) →ₗ[ℂ] Sq (Space m (U ⊕ Q) Unit))
    (Z : Sq (Space m (U ⊕ Q) Unit))
    (hs : ManySupport m U Q R Unit * choiOnPairs T = choiOnPairs T)
    (hz : ManySpace m Unit (FloorP U Q) * Z = Z) :
    ManySupport m U Q R Unit * choiOnPairs (T + ResetTrace (Space m (U ⊕ Q) R) Z) =
      choiOnPairs (T + ResetTrace (Space m (U ⊕ Q) R) Z) := by
  rw [reset_choi_add,← reset_choi,Matrix.mul_add,hs,reset_support Z hz]

end NoncommutingTargetRates
