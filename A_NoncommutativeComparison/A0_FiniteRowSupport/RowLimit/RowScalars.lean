import RowLayer

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

def weight (X : Table T) (p : ℝ) (hp : 0 < p) : ArrayTable X where
  I := Unit
  row _ _ := p
  nn _ _ := hp.le
  equal _ _ _ := rfl
  inc _ _ _ _ _ := hp.ne'
  common := ⟨(),fun _ => hp.ne'⟩

def coef (X : Table T) (p : ℝ) : Layer (System X) :=
  if h : 0 < p then Layer.block (state (weight X p h)) else 0

theorem coef_zero (X : Table T) : coef X 0 = 0 := by simp [coef]

theorem coef_one (X : Table T) : coef X 1 = 1 := by
  rw [coef,dite_eq_left zero_lt_one]
  rfl

theorem scalar_sum (X : Table T) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    state (weight X (p+q) (add_pos hp hq)) =
      state (weight X p hp) + state (weight X q hq) := by
  have pos := add_pos hp hq
  apply Quotient.sound
  constructor
  · refine ⟨fun _ _ => 1,fun _ _ => zero_le_one,fun _ => ?_,fun t i => ?_⟩
    · change ∑ _ : Unit, (1:ℝ) = 1
      simp
    change ∑ j : Unit ⊕ Unit, 1 * Sum.elim (fun _ => p) (fun _ => q) j = p + q
    simp [Fintype.sum_sum_type]
  let f : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => p/(p+q)) (fun _ => q/(p+q))
  refine ⟨fun i _ => f i,?_,?_,?_⟩
  · intro i _
    cases i
    · exact div_nonneg hp.le pos.le
    exact div_nonneg hq.le pos.le
  · intro _
    change ∑ i : Unit ⊕ Unit, f i = 1
    simp [Fintype.sum_sum_type,f,← add_div,div_self pos.ne']
  intro _ i
  change Unit ⊕ Unit at i
  change ∑ _ : Unit, f i * (p+q) = Sum.elim (fun _ => p) (fun _ => q) i
  cases i <;> simp [f,pos.ne']

theorem scalar_mul (X : Table T) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    state (weight X (p*q) (mul_pos hp hq)) =
      state (weight X p hp) * state (weight X q hq) := by
  change _ = state (join (weight X p hp) (weight X q hq))
  exact relabel_eq (Equiv.prodUnique Unit Unit).symm (fun _ _ => rfl)

theorem coef_add (X : Table T) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    coef X (p+q) = coef X p + coef X q := by
  rcases hp.eq_or_lt with e|hp
  · rw [← e,zero_add,coef_zero,zero_add]
  rcases hq.eq_or_lt with e|hq
  · rw [← e,add_zero,coef_zero,add_zero]
  unfold coef
  rw [dite_eq_left (add_pos hp hq),dite_eq_left hp,dite_eq_left hq,scalar_sum,layer_plus]

theorem coef_mul (X : Table T) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    coef X (p*q) = coef X p * coef X q := by
  rcases hp.eq_or_lt with e|hp
  · rw [← e,zero_mul,coef_zero,zero_mul]
  rcases hq.eq_or_lt with e|hq
  · rw [← e,mul_zero,coef_zero,mul_zero]
  unfold coef
  rw [dite_eq_left (mul_pos hp hq),dite_eq_left hp,dite_eq_left hq,scalar_mul,layer_times]

end RowCompare

#print axioms RowCompare.weight
#print axioms RowCompare.coef
#print axioms RowCompare.coef_zero
#print axioms RowCompare.coef_one
#print axioms RowCompare.scalar_sum
#print axioms RowCompare.scalar_mul
#print axioms RowCompare.coef_add
#print axioms RowCompare.coef_mul
