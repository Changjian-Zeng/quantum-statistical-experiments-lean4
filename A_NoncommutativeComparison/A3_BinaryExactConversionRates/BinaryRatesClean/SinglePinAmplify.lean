import SinglePinNatural

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open JointLift JointGrid
variable {X M H : Sq I} {A : Sq G} {s : ℝ} {Φ : CPTPMap G I}

variable {Ψ : CPTPMap I G} {J : Type} [Fintype J] [DecidableEq J]

theorem pin_mass_amp (J : Type) [Fintype J] [DecidableEq J] (h : M.PosDef) (t : ℝ) :
    massPower ((1:Sq J) ⊗ₖ M) t = (1:Sq J) ⊗ₖ massPower M t := by
  obtain ⟨P,_,p,e,_,_⟩ := unit_spectrum (Matrix.PosSemidef.one : (1:Sq J).PosSemidef)
  obtain ⟨Q,m,q,hm,me⟩ := mass_spectrum h
  have pu : binEval P (fun _ => 1) = 1 := by simpa only [binEval,one_smul] using p.total
  rw [← me,mass_power q hm,← pu,product_eval,product_eval,
    mass_power (product_family p q) (fun i => mul_pos one_pos (hm i.2))]
  simp only [one_mul]

theorem pin_amp_left (A : Sq I) (B : Sq (J × I)) (i j : J) :
    (((1:Sq J) ⊗ₖ A) * B).submatrix (Prod.mk i) (Prod.mk j) =
      A * B.submatrix (Prod.mk i) (Prod.mk j) := by
  ext k l : 1
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

theorem pin_amp_right (A : Sq I) (B : Sq (J × I)) (i j : J) :
    (B * ((1:Sq J) ⊗ₖ A)).submatrix (Prod.mk i) (Prod.mk j) =
      B.submatrix (Prod.mk i) (Prod.mk j) * A := by
  ext k l : 1
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem pin_amp_dual (Ψ : CPTPMap I G) (T : Sq (J × G)) (i j : J) :
    (meanDualApply (amp J Ψ) T).submatrix (Prod.mk i) (Prod.mk j) =
      meanDualApply Ψ (T.submatrix (Prod.mk i) (Prod.mk j)) := by
  ext k l : 1
  rw [Matrix.submatrix_apply,meanDualApply,meanDualApply,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  change ((((1:Sq J) ⊗ₖ Ψ.kraus z)ᴴ * T * ((1:Sq J) ⊗ₖ Ψ.kraus z)) (i,k) (j,l)) = _
  rw [conjTranspose_kronecker,conjTranspose_one]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem pin_blocks_ext {S T : Sq (J × I)}
    (h : ∀ i j : J, S.submatrix (Prod.mk i) (Prod.mk j) =
      T.submatrix (Prod.mk i) (Prod.mk j)) : S = T := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  exact congrArg (fun M : Sq I => M a b) (h i j)

theorem ColumnAction.amplify (h : ColumnAction Φ Ψ M X A s)
    (J : Type) [Fintype J] [DecidableEq J] :
    ColumnAction (amp J Φ) (amp J Ψ)
      ((1:Sq J) ⊗ₖ M) ((1:Sq J) ⊗ₖ X) ((1:Sq J) ⊗ₖ A) s := by
  refine ⟨positive_kron Matrix.PosDef.one h.pos,Matrix.PosSemidef.one.kronecker h.src,
    Matrix.PosSemidef.one.kronecker h.tgt,?_,?_,?_,?_,?_⟩
  · rw [← one_kronecker_one, amp_kron,h.id]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,h.central]
  · intro T
    refine pin_blocks_ext fun i j => ?_
    rw [pin_amp_left,pin_amp_right,amp_block,h.comm]
  · intro T
    refine pin_blocks_ext fun i j => ?_
    rw [pin_amp_dual,pin_mass_amp J h.pos,pin_amp_left,amp_block,h.adj]
  · intro T
    refine pin_blocks_ext fun i j => ?_
    rw [amp_block,pin_amp_right,pin_amp_left,pin_mass_amp J h.pos,pin_amp_left,
      pin_amp_right,pin_amp_left,amp_block,h.cov]

theorem ColumnAction.full (h : ColumnAction Φ Ψ M X A s) (hu : s < 1) :
    Full Φ A X s 0 ∧ Full Ψ X A s 0 :=
  ⟨fun J _ _ => ((h.amplify J).sign hu).1,fun J _ _ => ((h.amplify J).sign hu).2⟩


end PinnedRates
#print axioms PinnedRates.pin_mass_amp
#print axioms PinnedRates.pin_amp_left
#print axioms PinnedRates.pin_amp_right
#print axioms PinnedRates.pin_amp_dual
#print axioms PinnedRates.pin_blocks_ext
#print axioms PinnedRates.ColumnAction.amplify
#print axioms PinnedRates.ColumnAction.full