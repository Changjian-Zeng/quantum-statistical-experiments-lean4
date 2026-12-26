import TransformRead

noncomputable section
namespace RowMaximum
open QuantumCommon RowLists ListSpectrum RowCompare RowTransform Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {T : Type} {X : Table T}


structure Scale (X : Table T) where
  U : System X
  v : System X → ℝ
  norm : totalMass U = 1
  unit : v U = 1
  mul : ∀ A B, v (A*B) = v A + v B
  join : ∀ {A B}, totalMass A = totalMass B → v (A+B) = max (v A) (v B)
  mono : ∀ {A B}, reaches A B → v A ≤ v B
  large : ∀ A B, ∃ n : ℕ, v (A+B) < v (A*U^n+B)

namespace Scale
variable (p : Scale X)

theorem shift (A : System X) (n : ℕ) : p.v (A*p.U^n) = p.v A + n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,← mul_assoc,p.mul,h,p.unit,Nat.cast_succ,add_assoc]

theorem mass (A : System X) (n : ℕ) : totalMass (A*p.U^n) = totalMass A := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,← mul_assoc,total_prod,h,p.norm,mul_one]

theorem rectangle {A B C D : System X} (x : totalMass A = totalMass B)
    (y : totalMass C = totalMass D) :
    max (p.v (A+C)) (p.v (B+D)) = max (p.v (A+D)) (p.v (B+C)) := by
  rw [← p.join (show totalMass (A+C) = totalMass (B+D) by rw [total_sum,total_sum,x,y]),
    ← p.join (show totalMass (A+D) = totalMass (B+C) by rw [total_sum,total_sum,x,y])]
  congr 1
  ac_rfl

theorem basis (A B : System X) (n : ℕ) :
    max (p.v (A*p.U^n+B)) (p.v (A+B*p.U^n)) = p.v (A+B)+n := by
  have q := p.rectangle (p.mass A n) (p.mass B n).symm
  rw [← add_mul,p.shift,max_eq_left (le_add_of_nonneg_right (Nat.cast_nonneg _))] at q
  exact q

theorem base_bound (A B : System X) (n : ℕ) :
    p.v (A*p.U^n+B) ≤ p.v (A+B)+n :=
  (le_max_left _ _).trans_eq (p.basis A B n)

theorem strict (A B : System X) {n : ℕ} (h : p.v (A+B) < p.v (A*p.U^n+B)) (k : ℕ) :
    p.v (A*p.U^(n+k)+B) = p.v (A*p.U^n+B)+k := by
  have q := p.rectangle (p.mass A (n+k)) (p.mass B k).symm
  rw [show A*p.U^(n+k)+B*p.U^k = (A*p.U^n+B)*p.U^k by
    rw [add_mul,pow_add,mul_assoc],p.shift,max_eq_left (h.le.trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))] at q
  have u := (le_max_right _ _).trans_eq (p.basis A B k)
  exact (max_eq_iff.mp q).elim (fun x => x.1) fun x =>
    False.elim ((ne_of_lt (lt_of_le_of_lt u (add_lt_add_left h (k:ℝ)))) x.1)

theorem settles (A B : System X) :
    ∃ d : ℝ, ∀ᶠ n : ℕ in atTop, p.v (A*p.U^n+B) = d+n := by
  obtain ⟨n,h⟩ := p.large A B
  refine ⟨p.v (A*p.U^n+B)-n,?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [p.strict A B h,Nat.cast_add]
  ring

def leading (A B : System X) : ℝ := (p.settles A B).choose

theorem late (A B : System X) :
    ∀ᶠ n : ℕ in atTop, p.v (A*p.U^n+B) = p.leading A B+n := (p.settles A B).choose_spec

theorem normalized (A B : System X) (e : totalMass A = totalMass B) :
    p.leading A B = p.v A := by
  obtain ⟨k,h⟩ := exists_nat_gt (p.v B-p.v A)
  obtain ⟨n,g,l⟩ := ((p.late A B).and (eventually_ge_atTop k)).exists
  have u : (k:ℝ) ≤ n := by exact_mod_cast l
  rw [p.join ((p.mass A n).trans e),p.shift,max_eq_left (by linarith)] at g
  linarith

end Scale
end RowMaximum