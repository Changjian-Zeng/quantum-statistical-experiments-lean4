import PairCenter

noncomputable section
namespace SpinPair
open Module Matrix ContinuousLinearMap BlockDiagMemory QuantumCommon SpinGrouped PairedTransfer
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000

variable {G H I J : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
   [Fintype I] [Fintype J]
   {n m k : ℕ} {p q c s r z t : ℝ}
   {w : I → ℝ} {f : J → ℝ} {P : I → J → ℂ}

theorem frame (Φ : CPTPMap G H) :
    ∃ U : Fin Φ.krausLen → Space G →L[ℂ] Space H,
      (∀ x y, ∑ j, ⟪U j x,U j y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
      ∀ S, send U (operator G S) = operator H (Φ.apply S) := by
  let U := fun j => (Matrix.toLin (EuclideanSpace.basisFun G ℂ).toBasis
    (EuclideanSpace.basisFun H ℂ).toBasis (Φ.kraus j)).toContinuousLinearMap
  have e (j) : coordinates (U j) = Φ.kraus j := by
    exact LinearMap.toMatrix_toLin _ _ _
  have tp : ∑ j, (adjoint (U j)).comp (U j) = 1 := by
    apply (operator G).symm.injective
    change coordinates (∑ j, (adjoint (U j)).comp (U j)) = (operator G).symm 1
    rw [map_one,coordinates_sum]
    simpa only [coordinates_comp,coordinates_adjoint,e] using
      (show ∑ j, (coordinates (U j))ᴴ * coordinates (U j) = 1 by
        simpa only [e] using Φ.trace_preserving)
  refine ⟨U,fun x y => ?_,fun S => ?_⟩
  · have eq := congrArg (fun a : Space G →L[ℂ] Space G => ⟪x,a y⟫_ℂ) tp
    simpa only [_root_.sum_apply,ContinuousLinearMap.comp_apply,
      _root_.one_apply_eq_self,inner_sum,adjoint_inner_right] using eq
  apply (operator H).symm.injective
  change coordinates (∑ j, ((U j).comp (operator G S)).comp (adjoint (U j))) = (operator H).symm (operator H (Φ.apply S))
  rw [StarAlgEquiv.symm_apply_apply]
  simp only [coordinates_sum,coordinates_comp,coordinates_adjoint,e,
    coordinates_square (operator G S),StarAlgEquiv.symm_apply_apply]
  rfl

theorem transport {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ l, spinPairExact X Y p q c s l) (hm : m ≤ n)
    (h : Realizes w f P k r (allocation p z (1 : Spin n)) (allocation q t (spinTurn c s n))) :
    Realizes w f P k r (allocation p z (1 : Spin m)) (allocation q t (spinTurn c s m)) := by
  let A (i : Bool) := if i then Y else X
  have ht : ∀ i, (A i).trace = 1 := fun i => by cases i; exact hx.2; exact hy.2
  obtain ⟨Ψ,e⟩ := discard_power A ht hm
  obtain ⟨_,ξ,_,x,_,y⟩ := basis n
  obtain ⟨ζ,_,a,_,b,_⟩ := basis m
  let Φ := ζ.comp (Ψ.comp ξ)
  have d : Φ.apply (density p (1 : Spin n)) = density p (1 : Spin m) := by
    have i : Ψ.apply (tensorPowerMat X n) = tensorPowerMat X m := e false
    simp only [Φ,density,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
      CPTPMap.comp_apply,x,i,a]
  have g : Φ.apply (density q (spinTurn c s n)) = density q (spinTurn c s m) := by
    have i : Ψ.apply (tensorPowerMat Y n) = tensorPowerMat Y m := e true
    change Φ.apply (spinSecond q c s n) = spinSecond q c s m
    rw [show Φ = ζ.comp (Ψ.comp ξ) from rfl,CPTPMap.comp_apply,CPTPMap.comp_apply,y,i,b]
  obtain ⟨U,cr,send_eq⟩ := frame Φ
  obtain ⟨D,inst,V,W,l,u,eq,rk,lw,uw⟩ := h
  refine ⟨_,inferInstance,_,_,lift_side (lift_energy cr) zero_le_one l (by simp),
    lift_side (lift_energy cr) zero_le_one u (by simp),lift_cross cr eq,
    fun z => (lift_width U V W z).trans (rk z.1),?_,?_⟩
  · apply le_trans (lift_output U _ _ lw)
    rw [allocation,map_smul,send_eq,d]
    exact le_rfl
  apply le_trans (lift_output U _ _ uw)
  rw [allocation,map_smul,send_eq,g]
  exact le_rfl

end SpinPair
