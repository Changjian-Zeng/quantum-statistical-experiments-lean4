import MaximumShift

noncomputable section
namespace RowMaximum
open QuantumCommon RowLists ListSpectrum RowCompare RowTransform Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {T : Type} {X : Table T}

namespace Scale
variable (p : Scale X)

theorem sum_rule (A B C : System X) :
    p.leading (A+B) C = max (p.leading A (B+C)) (p.leading B (A+C)) := by
  obtain ⟨k,u⟩ := exists_nat_gt (p.v (A+(B+C))-p.leading (A+B) C)
  obtain ⟨n,g,a,b,hk⟩ := ((p.late (A+B) C).and ((p.late A (B+C)).and
    ((p.late B (A+C)).and (eventually_ge_atTop k)))).exists
  have t : (k:ℝ) ≤ n := by exact_mod_cast hk
  have e := p.rectangle (p.mass A n) (show totalMass (B+C) = totalMass (B*p.U^n+C) by
    rw [total_sum,total_sum,p.mass])
  rw [a,show A+(B*p.U^n+C) = B*p.U^n+(A+C) by ac_rfl,b,
    ← add_assoc,← add_mul,g,max_eq_left (show p.v (A+(B+C)) ≤ p.leading (A+B) C + n by linarith),max_add_add_right] at e
  exact (add_right_cancel e).symm

theorem product_rule (A B C D : System X) :
    p.leading (A*C) (A*D+B*C+B*D) = p.leading A B + p.leading C D := by
  let S := A*C
  let L := A*D+B*C
  let T := B*D
  have stretch : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n n) tendsto_id
  obtain ⟨k,g⟩ := exists_nat_gt (p.v (S+(L+T))-p.leading S (L+T))
  obtain ⟨n,e,a,b,hk⟩ := ((stretch.eventually (p.late S (L+T))).and
    ((p.late A B).and ((p.late C D).and (eventually_ge_atTop k)))).exists
  change p.v (S * p.U^(n+n) + (L+T)) = p.leading S (L+T) + ((n+n:ℕ):ℝ) at e
  rw [Nat.cast_add] at e
  have t : (k:ℝ) ≤ n := by exact_mod_cast hk
  have w := p.rectangle (p.mass S (n+n)) (show totalMass (L*p.U^n+T) = totalMass (L+T)
    by rw [total_sum,total_sum,p.mass])
  have eq : S*p.U^(n+n)+(L*p.U^n+T) = (A*p.U^n+B)*(C*p.U^n+D) := by
    unfold S L T
    simp only [pow_add,add_mul,mul_add]
    ac_rfl
  have r := p.base_bound L (S+T) n
  rw [show L*p.U^n+(S+T) = S+(L*p.U^n+T) by ac_rfl,
    show L+(S+T) = S+(L+T) by ac_rfl] at r
  rw [eq,p.mul,a,b,e,max_eq_left (show p.v (S+(L*p.U^n+T)) ≤ p.leading S (L+T)+(n+n:ℝ) by linarith)] at w
  have ab := (max_eq_iff.mp w).elim (fun x => x.1) (fun x => False.elim (by linarith [x.1,Nat.cast_nonneg (α:=ℝ) n]))
  change p.leading S (L+T) = _
  linarith

theorem context (A B C : System X) :
    p.leading A (B+C)-p.leading B (A+C) = p.leading A B-p.leading B A := by
  have x := p.product_rule A (B+C) B A
  have y := p.product_rule A B B (A+C)
  rw [show A*A+(B+C)*B+(B+C)*A = A*(A+C)+B*B+B*(A+C) by
    simp only [mul_add,add_mul]; ac_rfl] at x
  linarith

def reading (A : System X) := p.leading A 1-p.leading 1 A

theorem relative (A B : System X) :
    p.reading A - p.reading B = p.leading A B-p.leading B A := by
  have a := p.context A B 1
  have b := p.context A 1 B
  have c := p.context B 1 A
  rw [add_comm 1] at b
  rw [add_comm 1,add_comm B A] at c
  unfold reading
  linarith

theorem reading_one : p.reading 1 = 0 := sub_self _

theorem reading_add (A B : System X) :
    p.reading (A+B) = max (p.reading A) (p.reading B) := by
  have a := p.context A 1 B
  have b := p.context B 1 A
  rw [add_comm 1] at a
  rw [add_comm 1,add_comm B A] at b
  unfold reading
  rw [p.sum_rule,← a,← b,max_sub_sub_right]

theorem reading_mul (A B : System X) :
    p.reading (A*B) = p.reading A + p.reading B := by
  have u := p.product_rule A 1 B 1
  have v := p.product_rule 1 A 1 B
  simp only [mul_one,one_mul] at u v
  have w := p.context (A*B) 1 (A+B)
  rw [show 1+(A+B) = A+B+1 by ac_rfl,show A*B+(A+B) = B+A+A*B by ac_rfl,u,v] at w
  unfold reading
  linarith

end Scale
end RowMaximum