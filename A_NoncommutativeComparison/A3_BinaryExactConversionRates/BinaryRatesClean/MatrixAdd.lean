import MatrixPeak

noncomputable section
namespace PeakForms
open JointGrid CongruentForms RegularBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

variable {L : Type} {D : ℝ} {M : ∀ X : Packet L, Sq X.D}

theorem power_direct_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Sq I} {B : Sq J} (ha : A.PosDef) (hb : B.PosDef) (D : ℝ) :
    massPower (fromBlocks A 0 0 B) D =
      fromBlocks (massPower A D) 0 0 (massPower B D) := by
  let U : Matrix I (I ⊕ J) ℂ := fromCols 1 0
  let V : Matrix J (I ⊕ J) ℂ := fromCols 0 1
  have e : fromRows U V = (1 : Sq (I ⊕ J)) := by
    ext (i|i) (j|j) <;> simp [U,V,Matrix.one_apply]
  have hu : U * fromBlocks A 0 0 B = A * U := by
    simp [U,fromCols_mul_fromBlocks,Matrix.mul_fromCols]
  have hv : V * fromBlocks A 0 0 B = B * V := by
    simp [V,fromCols_mul_fromBlocks,Matrix.mul_fromCols]
  have h := (positive_sum ha hb).posSemidef
  have l := mass_intertwine h ha.posSemidef hu D
  have r := mass_intertwine h hb.posSemidef hv D
  rw [← Matrix.one_mul (massPower _ _),← e,fromRows_mul,l,r]
  ext (i|i) (j|j) <;> simp [U,V,Matrix.mul_fromCols]

theorem trace_add (_hd : 0 < D) (hp : ∀ X, (M X).PosDef)
    (ha : ∀ X Y, M (X.sum Y) = fromBlocks (M X) 0 0 (M Y)) (X Y : Packet L) :
    traceValue M D (X.sum Y) = traceValue M D X + traceValue M D Y := by
  unfold traceValue
  rw [ha X Y]
  change (massPower (fromBlocks (M X) 0 0 (M Y)) D).trace.re = _
  rw [power_direct_sum (hp X) (hp Y)]
  simp [Matrix.trace,Fintype.sum_sum_type]

theorem trace_unitary (_hd : 0 < D) (hp : ∀ X, (M X).PosDef)
    (hu : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ*U = 1 → U*Uᴴ = 1 →
      (∀ i, U * X.val i = Y.val i * U) → U * M X = M Y * U)
    (X Y : Packet L) (U : Matrix Y.D X.D ℂ) (a : Uᴴ*U = 1) (b : U*Uᴴ = 1)
    (e : ∀ i, U * X.val i = Y.val i * U) : traceValue M D X = traceValue M D Y := by
  have t := mass_intertwine (hp X).posSemidef (hp Y).posSemidef (hu X Y U a b e) D
  have h := Matrix.trace_mul_comm Uᴴ (U * massPower (M X) D)
  rw [← Matrix.mul_assoc,a,Matrix.one_mul,t,Matrix.mul_assoc,b,Matrix.mul_one] at h
  exact congrArg Complex.re h

end PeakForms
#print axioms PeakForms.power_direct_sum
#print axioms PeakForms.trace_add
#print axioms PeakForms.trace_unitary
