import TransformFactor

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}
variable [Fintype T] (s : Scale X)

theorem scaled_zero (A B : System X) :
    V s (inverse A * B) = V s B := by
  rw [val_prod]
  have h : V s (inverse A) = 0 := val_ray s _ _ _
  rw [h,mul_zero,zero_mul,zero_add,add_zero]

theorem balanced (A B : System X) {Z W : System X} (h : totalMass Z = totalMass W) :
    V s (A*Z+B*W) - V s (A*W+B*W) = influence s A B * (V s Z - V s W) := by
  have e (Y : System X) (hY : totalMass Y = totalMass W) :
      V s (A*Y+B*W) = V s (A*record (rep Y)+B*record (rep W)) := by
    rw [← scaled_zero s W (A*Y+B*W),mul_add,mul_left_comm (inverse W) B,rep_record,
      ← inverse_eq hY,mul_left_comm (inverse Y) A,rep_record]
  rw [e Z h,e W rfl]
  have k := val_exchange s (A := A*record (rep Z)) (B := A*record (rep W))
    (C := B*record (rep W)) (D := B) (by rw [total_prod,total_prod,total_lift,total_lift])
      (by rw [total_prod,total_lift,mul_one])
  have u := factor s A B (total_lift (rep Z))
  have v := factor s A B (total_lift (rep W))
  rw [val_projection] at u v
  unfold delta at u v
  rw [k]
  linarith

theorem influence_pair (A B : System X) : influence s A B + influence s B A = J s (A+B) := by
  have h := val_exchange s (A := A*U s) (B := A) (C := B) (D := B*U s)
    (by rw [total_prod,unit_total,mul_one]) (by rw [total_prod,unit_total,mul_one])
  rw [← add_mul,val_prod,val_source] at h
  unfold J influence delta
  rw [add_comm (B*_),add_comm B A]
  linarith

theorem influence_sum (A B C : System X) :
    influence s (A+B) C = influence s A (B+C) + influence s B (A+C) := by
  have h := val_exchange s (A := A*U s) (B := A) (C := B+C) (D := B*U s+C)
    (by rw [total_prod,unit_total,mul_one]) (by rw [total_sum,total_sum,total_prod,
      unit_total,mul_one])
  unfold influence delta
  rw [add_mul,add_assoc,add_assoc,add_left_comm B A,add_left_comm (B*_) A]
  linarith

theorem influence_prod (A B C D : System X) :
    influence s (A*C) (A*D+B*(C+D)) = influence s A B * influence s C D := by
  have h := balanced s A B (Z := C*U s+D) (W := C+D)
    (by rw [total_sum,total_sum,total_prod,unit_total,mul_one])
  rw [mul_add A,mul_add A C D,← mul_assoc A C,add_assoc,add_assoc] at h
  exact h

theorem influence_nonneg (A B : System X) : 0 ≤ influence s A B :=
  delta_pos s A B (unit_total s)

theorem influence_strict (A B : System X) : 0 < influence s A B := by
  obtain ⟨L,R,p,hp,h1,h2⟩ := split_parts A B
  have h3 : totalMass (A*L*U s) = fun _ => p := by
    rw [total_prod,unit_total,mul_one,h1]
  have k : influence s (A*L) (A*R+B*(L+R)) = p * J s (A*L) := by
    rw [influence,delta,val_scaled s hp h3 h2,val_scaled s hp h1 h2,val_prod,val_source,J]
    ring
  rw [influence_prod] at k
  exact pos_of_mul_pos_left ((mul_pos hp.1 (J_pos s (A*L))).trans_eq k.symm)
    (influence_nonneg s L R)

end RowTransform

#print axioms RowTransform.scaled_zero
#print axioms RowTransform.balanced
#print axioms RowTransform.influence_pair
#print axioms RowTransform.influence_sum
#print axioms RowTransform.influence_prod
#print axioms RowTransform.influence_nonneg
#print axioms RowTransform.influence_strict
