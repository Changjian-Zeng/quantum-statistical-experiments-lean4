import RayBound
import OrdinaryTop

noncomputable section
namespace RayForms
open JointGrid CongruentForms ExteriorPowers Real Matrix QCert QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 850000

variable {D E L : Type} {X Y : Packet L}

theorem tensor_order {A A' : Sq D} {B B' : Sq E}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (p : A ≤ A') (q : B ≤ B') :
    A ⊗ₖ B ≤ A' ⊗ₖ B' := by
  have h : A'.PosSemidef := by
    simpa only [sub_add_cancel] using (Matrix.le_iff.mp p).add ha
  have e : A' ⊗ₖ B' - A ⊗ₖ B = (A'-A) ⊗ₖ B + A' ⊗ₖ (B'-B) := by
    ext x y : 1
    simp only [Matrix.sub_apply,Matrix.add_apply,kroneckerMap_apply]
    ring
  apply Matrix.le_iff.mpr
  rw [e]
  exact ((Matrix.le_iff.mp p).kronecker hb).add (h.kronecker (Matrix.le_iff.mp q))

def Branch.prod (u : Branch X) (v : Branch Y) : Branch (X.prod Y) where
  Y := u.Y.prod v.Y
  U := u.U ⊗ₖ v.U
  s := fun i => u.s i * v.s i
  nn := fun i => mul_nonneg (u.nn i) (v.nn i)
  le := by
    intro i
    have e := tensor_order ((X.hp i).posSemidef.mul_mul_conjTranspose_same u.U)
      ((Y.hp i).posSemidef.mul_mul_conjTranspose_same v.U) (u.le i) (v.le i)
    rw [mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker,
      smul_kronecker,kronecker_smul,smul_smul] at e
    exact e

theorem Branch.prod_gram (u : Branch X) (v : Branch Y) :
    (u.prod v).gram = u.gram ⊗ₖ v.gram := by
  change (u.U ⊗ₖ v.U)ᴴ * (u.U ⊗ₖ v.U) = _
  rw [conjTranspose_kronecker,← mul_kronecker_mul]
  rfl

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem prod_radius (h : Ordinary c g) (X Y : Packet L) :
    symRadius c g (X.prod Y) = symRadius c g X * symRadius c g Y := by
  rcases isEmpty_or_nonempty X.D with e|p
  · let _ : IsEmpty (X.prod Y).D := inferInstanceAs (IsEmpty (X.D × Y.D))
    rw [radius_empty h (X.prod Y),radius_empty h X,zero_mul]
  rcases isEmpty_or_nonempty Y.D with e|q
  · let _ : IsEmpty (X.prod Y).D := inferInstanceAs (IsEmpty (X.D × Y.D))
    rw [radius_empty h (X.prod Y),radius_empty h Y,mul_zero]
  exact (ordinary_top h).mul X Y p q

theorem Branch.prod_val (h : Ordinary c g) (u : Branch X) (v : Branch Y) :
    (u.prod v).val c g = u.val c g * v.val c g := by
  have e : weightFactor c (fun i => u.s i * v.s i) = weightFactor c u.s * weightFactor c v.s := by
    unfold weightFactor
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (u.nn i) (v.nn i)
  change weightFactor c (fun i => u.s i * v.s i) * symRadius c g (u.Y.prod v.Y) = _
  rw [e,prod_radius h,Branch.val,Branch.val]
  ring

theorem Bound.prod {A : Sq X.D} {B : Sq Y.D} {a b : ℝ} (h : Ordinary c g)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (p : Bound c g X A a) (q : Bound c g Y B b) :
    Bound c g (X.prod Y) (A ⊗ₖ B) (a*b) := by
  have nn := p.nonneg h
  obtain ⟨I,fi,f,hf,pf⟩ := p
  obtain ⟨J,fj,k,hk,pk⟩ := q
  refine ⟨I × J,inferInstance,fun r => (f r.1).prod (k r.2),?_,?_⟩
  · refine (tensor_order ha hb hf hk).trans_eq ?_
    simp only [Branch.prod_gram]
    change (∑ i, (f i).gram) ⊗ₖ (∑ j, (k j).gram) =
      ∑ r : I × J, (f r.1).gram ⊗ₖ (k r.2).gram
    rw [Fintype.sum_prod_type]
    ext x y : 1
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [Fintype.sum_prod_type,Branch.prod_val h,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul pf pk (Finset.sum_nonneg fun j _ => (k j).nn_val h) nn

end RayForms
#print axioms RayForms.tensor_order
#print axioms RayForms.Branch.prod
#print axioms RayForms.Branch.prod_gram
#print axioms RayForms.prod_radius
#print axioms RayForms.Branch.prod_val
#print axioms RayForms.Bound.prod
