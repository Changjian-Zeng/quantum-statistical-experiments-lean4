import TransformWeights

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}
variable [Fintype T] (s : Scale X)

def H (A : System X) := influence s A 1 / influence s 1 A

theorem H_pos (A : System X) : 0 < H s A :=
  div_pos (influence_strict s _ _) (influence_strict s _ _)

theorem H_one : H s 1 = 1 := div_self (influence_strict s _ _).ne'

theorem H_swap (A C : System X) :
    influence s A (1+C) = H s A * influence s 1 (A+C) := by
  have e : influence s A 1 * influence s 1 (A+C) =
      influence s 1 A * influence s A (1+C) := by
    rw [← influence_prod,← influence_prod,mul_one,one_mul,one_mul]
    congr 1
    simp only [mul_add,one_mul,mul_one]
    ac_rfl
  rw [H,div_mul_eq_mul_div,eq_div_iff (influence_strict s _ _).ne',mul_comm]
  exact e.symm

theorem H_sum (A B : System X) : H s (A+B) = H s A + H s B := by
  rw [H,div_eq_iff (influence_strict s _ _).ne',influence_sum,add_comm B 1,
    add_comm A 1,H_swap,H_swap,add_comm B A,add_mul]

theorem H_prod (A B : System X) : H s (A*B) = H s A * H s B := by
  unfold H
  rw [div_mul_div_comm,← influence_prod,← influence_prod]
  simp only [mul_one,one_mul,mul_add]
  have u := H_swap s (A*B) (A+B)
  rw [show A + (B + 1) = 1+(A+B) by ac_rfl,show B+(A+A*B)=A*B+(A+B) by ac_rfl,u,
    mul_div_cancel_right₀ _ (influence_strict s _ _).ne']
  rfl

theorem H_normal {A : System X} (h : totalMass A = 1) : H s A = J s A := by
  have v : totalMass (A*U s) = totalMass (1 : System X) := by rw [total_prod,h,unit_total,mul_one,total_one]
  have u : totalMass (1*U s) = totalMass A := by rw [one_mul,unit_total,h]
  rw [H,div_eq_iff (influence_strict s _ _).ne',influence,influence,delta,delta,val_half s v,
    val_half s (h.trans (total_one _).symm),val_half s u,val_half s ((total_one _).trans h.symm)]
  rw [val_prod,one_mul,val_source,val_one,J]
  ring

theorem H_record (A : Laws X) : H s (record A) = 1 + s.d * s.p (s.f A.val) := by
  rw [H_normal s (total_lift A),J,V,score_record s.hf.toNormalized]

theorem H_split (A : System X) : H s A = H s (density A) * J s A := by
  have e := H_prod s (density A) (record (rep A))
  rw [rescale,H_normal s (total_lift _),J,val_projection] at e
  exact e

omit [Fintype T] in
theorem reaches_density {A B : System X} (h : reaches A B) : density A = density B := by
  have e : totalMass A = totalMass B := by
    revert h
    exact Quotient.inductionOn₂ A B fun _ _ h => funext (mass_eq h)
  unfold density
  exact relabel_eq (Equiv.refl Unit) fun i _ => congrFun e i

theorem H_increasing (hd : 0 < s.d) {A B : System X} (h : reaches A B) : H s A ≤ H s B := by
  rw [H_split s A,H_split s B,reaches_density h]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (val_mono s h) hd.le)) (H_pos s _).le

theorem H_decreasing (hd : s.d < 0) {A B : System X} (h : reaches A B) : H s B ≤ H s A := by
  rw [H_split s B,H_split s A,reaches_density h]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonpos_left (val_mono s h) hd.le)) (H_pos s _).le

end RowTransform

#print axioms RowTransform.H
#print axioms RowTransform.H_pos
#print axioms RowTransform.H_one
#print axioms RowTransform.H_swap
#print axioms RowTransform.H_sum
#print axioms RowTransform.H_prod
#print axioms RowTransform.H_normal
#print axioms RowTransform.H_record
#print axioms RowTransform.H_split
#print axioms RowTransform.reaches_density
#print axioms RowTransform.H_increasing
#print axioms RowTransform.H_decreasing
