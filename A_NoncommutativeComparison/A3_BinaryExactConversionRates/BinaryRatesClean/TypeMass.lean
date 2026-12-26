import TypeCountExact

noncomputable section
namespace RayForms
open CongruentForms
set_option maxHeartbeats 600000

theorem factorial_le_scale (a b k : ℕ) (h : b+k ≤ a) :
    (b+k).factorial ≤ a^k * b.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ',mul_assoc]
    exact Nat.mul_le_mul h (ih (by omega))

theorem scale_le_factorial (a k : ℕ) : a^k * a.factorial ≤ (a+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ',mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

theorem count_max (a b : ℕ) : a^b * a.factorial ≤ a^a * b.factorial := by
  rcases le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (scale_le_factorial _ _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ (factorial_le_scale _ _ _ le_rfl)

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem type_count_max (t u : ↥(typeSet D n)) :
    multiplicity n u.val * (∏ i, t.val i ^ u.val i) ≤
      multiplicity n t.val * (∏ i, t.val i ^ t.val i) := by
  have h := Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) (s:=Finset.univ) (fun i _ => count_max (t.val i) (u.val i))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib] at h
  have p : 0 < ∏ i, (t.val i).factorial := Finset.prod_pos fun i _ => Nat.factorial_pos _
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,mul_right_comm (multiplicity n t.val),multiplicity_factorial t,
    ← multiplicity_factorial u,mul_assoc,mul_comm (∏ i, (u.val i).factorial)]
  exact Nat.mul_le_mul_left _ h

theorem type_mass (t : ↥(typeSet D n)) :
    n^n ≤ (n+1)^Fintype.card D * (multiplicity n t.val * (∏ i, t.val i ^ t.val i)) := by
  let a (w : Fin n → D) := ∏ i, t.val (w i)
  have eq : (∑ u : ↥(typeSet D n), multiplicity n u.val * (∏ i, t.val i ^ u.val i)) =
      n^n := by
    have e := type_fiber a (fun w v h => by simp only [a,word_prod,h])
    have total : (∑ w, a w) = n^n := (Fintype.sum_pow t.val n).symm.trans
      (congrArg (· ^ n) (type_sum t.property))
    rw [total] at e
    simpa only [a,word_prod,repr_type,smul_eq_mul] using e
  refine le_trans eq.ge ?_
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => type_count_max t u)
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_coe,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (type_card D n))

end RayForms
#print axioms RayForms.factorial_le_scale
#print axioms RayForms.scale_le_factorial
#print axioms RayForms.count_max
#print axioms RayForms.type_count_max
#print axioms RayForms.type_mass
