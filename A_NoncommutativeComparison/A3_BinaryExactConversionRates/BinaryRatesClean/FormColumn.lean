import SplitFrame

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

variable {n : ℕ}

def meetColumn (u : Charts Z) (v : Charts B) (V : Matrix (Fin n → I) O ℂ) :=
  (rect u.H n)ᴴ * V * v.H

theorem form_column (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) {V : Matrix (Fin n → I) O ℂ} {m : ℝ}
    (hm : 0 < m) (e : ∀ i, fcBlock Z n i * V = (m:ℂ) • (V * B i)) (i : Fin 2) (s : ℝ) :
    tensorPowerMat (u.form i s) n * meetColumn u v V =
      Real.exp (-s * Real.log m) • (meetColumn u v V * v.form i s) := by
  obtain ⟨_,l⟩ := single_floor (hz i)
  obtain ⟨_,r⟩ := single_floor (hy i)
  obtain ⟨P,fP,x,S,a,b,_⟩ := u.spectrum hz i l
  obtain ⟨Q,fQ,y,T,c,d,_⟩ := v.spectrum hy i r
  have z := column_intertwine a c b d
    (row_pull (u.iso i) (v.iso i) (u.restore hz i) (v.restore hy i) hm (e i)) s
  have h : (rect (u.A i) n * rect (u.J i) n) * (rect (u.A i) n * rect (u.J i) n)ᴴ * V =
      V * ((v.A i * v.J i) * (v.A i * v.J i)ᴴ) := by
    rw [rect_mul,u.factor,v.factor,rect_star,rect_mul]
    exact scaled_meet hz hy u v hm e
  obtain ⟨t,g⟩ := column_corners (rect_isometry (u.iso i) n) (rect_isometry (u.j_iso i) n)
    (v.iso i) (v.j_iso i) h
  rw [rect_mul,u.factor,v.factor] at t g
  rw [u.form_eq hz i a,v.form_eq hy i c,expo_effect_tensor,expo_effect,meetColumn,
    Matrix.mul_assoc _ (rect (u.J i) n),← t,← Matrix.mul_assoc _ (_ * expo T _ s) (v.J i),
    ← Matrix.mul_assoc _ (v.J i)ᴴ (expo T _ s),g,Matrix.mul_assoc _ _ (expo T _ s),z,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Real.exp_add, neg_mul,neg_add_cancel,
    Real.exp_zero, one_smul]
  simp only [Matrix.mul_assoc]

end ArcOrder
#print axioms ArcOrder.meetColumn
#print axioms ArcOrder.form_column
