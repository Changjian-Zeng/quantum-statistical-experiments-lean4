import SinglePinCenter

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

structure ColumnAction (Φ : CPTPMap G I) (Ψ : CPTPMap I G)
    (M X : Sq I) (A : Sq G) (s : ℝ) : Prop where
  pos : M.PosDef
  src : X.PosSemidef
  tgt : A.PosSemidef
  id : Φ.apply 1 = M
  central : M * X = X * M
  comm : ∀ T, M * Φ.apply T = Φ.apply T * M
  adj : ∀ T, meanDualApply Ψ T = massPower M (-1) * Φ.apply T
  cov : ∀ T, Φ.apply (A * T * A) = massPower M s * (X * Φ.apply T * X)

theorem pin_action {E : Type} [Fintype E] {V : E → Matrix I G ℂ} (h : LeftData V)
    (hx : X.PosSemidef) (ha : A.PosSemidef) (mx : X ∈ leftSpace V)
    (act : ∀ j, V j * (A * A) = weightedForm (colMass V) s X * V j) :
    ColumnAction (kraus_channel V h.gram) (columnShrink V h.hp) (colMass V) X A s := by
  have mx' : Xᴴ ∈ leftSpace V := by rwa [hx.isHermitian.eq]
  have c := left_commute h.gram mx mx'
  have comm (T : Sq G) :
      colMass V * (kraus_channel V h.gram).apply T =
        (kraus_channel V h.gram).apply T * colMass V := by
    rw [kraus_channel_apply]
    apply left_commute h.gram (h.image T)
    simpa only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      using h.image Tᴴ
  refine ⟨h.hp,hx,ha,?_,c,comm,?_,?_⟩
  · simp only [kraus_channel_apply,Matrix.mul_one,RegularBridge.colMass]
  · intro T
    have e := RegularBridge.mass_commute h.hp (comm T) (-1/2)
    unfold columnShrink
    rw [regular_dual,← normal_square h.hp,Matrix.mul_assoc,
      e, ← Matrix.mul_assoc,kraus_channel_apply,Matrix.mul_sum,Matrix.sum_mul]
    have hh : (massPower (colMass V) (-1/2))ᴴ = massPower (colMass V) (-1/2) :=
      (mass_herm h.hp _).eq
    change (∑ j, ((V j)ᴴ * massPower (colMass V) (-1/2))ᴴ * T *
      ((V j)ᴴ * massPower (colMass V) (-1/2))) = _
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hh,Matrix.mul_assoc]
  · apply pin_center_covariance h.hp hx c ha (V := V) _ (kraus_channel_apply h.gram) comm
    intro i
    rw [act,weight_factor h mx mx',hx.isHermitian.eq]

theorem ColumnAction.sign (h : ColumnAction Φ Ψ M X A s) (hu : s < 1) :
    Point Φ A X s 0 ∧ Point Ψ X A s 0 := by
  constructor
  · intro T ht
    rw [mul_zero,exp_zero,one_mul]
    apply pin_recover_power h.pos h.id _ (ht.mul_mul_conjTranspose_same _)
      ((Φ.apply_posSemidef ht).mul_mul_conjTranspose_same _) hu
    · rw [h.tgt.isHermitian.eq,h.src.isHermitian.eq,h.cov]
    · rw [h.src.isHermitian.eq,← Matrix.mul_assoc M, ← Matrix.mul_assoc M,
        h.central,Matrix.mul_assoc X M, h.comm]
      simp only [Matrix.mul_assoc, h.central]
  · intro T ht
    rw [mul_zero,exp_zero,one_mul]
    refine pin_shrink_power h.pos h.id h.comm
      ((Ψ.apply_posSemidef ht).mul_mul_conjTranspose_same _) (ht.mul_mul_conjTranspose_same _) hu ?_
    intro P
    have a : (P * (A * Ψ.apply T * Aᴴ)).trace =
        (meanDualApply Ψ (A * P * A) * T).trace := by
      rw [h.tgt.isHermitian.eq,mean_dual_pairing,← Matrix.mul_assoc,
        Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [a,h.adj,h.cov,← Matrix.mul_assoc,pin_mass_product h.pos,
      show -1+s=s-1 by ring, h.src.isHermitian.eq]
    have b := RegularBridge.mass_commute h.pos h.central (s-1)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,b,Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc,Matrix.trace_mul_comm X]
    simp only [Matrix.mul_assoc]


end PinnedRates
#print axioms PinnedRates.ColumnAction
#print axioms PinnedRates.pin_action
#print axioms PinnedRates.ColumnAction.sign