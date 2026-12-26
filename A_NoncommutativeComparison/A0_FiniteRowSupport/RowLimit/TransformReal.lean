import TransformCharacter

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

def divided (c a : ℝ) := (Real.exp (c*a) - 1) / (Real.exp c - 1)

theorem div_monotone {c : ℝ} (hc : c ≠ 0) : StrictMono (divided c) := by
  intro x y h
  rcases hc.lt_or_gt with hn|hp
  · rw [divided,divided,div_eq_mul_inv,div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h hn)) 1)
      (inv_lt_zero.mpr (sub_neg.mpr (Real.exp_lt_one_iff.mpr hn)))
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hp)) 1)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp))

theorem div_nonzero {c : ℝ} (hc : c ≠ 0) : Real.exp c - 1 ≠ 0 :=
  sub_ne_zero.mpr (fun e => hc (Real.exp_injective (e.trans Real.exp_zero.symm)))

theorem div_exp {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    1 + (Real.exp c-1) * divided c a = Real.exp (c*a) := by
  rw [divided,mul_div_cancel₀ _ (div_nonzero hc),add_sub_cancel]

def exponential (hx : shared X) {f : Table T → ℝ} (hf : Stable X f) {c : ℝ} (hc : c ≠ 0)
    (he : AffineRule X (fun Y => Real.exp (c * f Y))) : Scale X where
  hx := hx
  f := f
  hf := hf
  p := divided c
  d := Real.exp c - 1
  mono := div_monotone hc
  zero := by simp [divided]
  one := by rw [divided,mul_one,div_self (div_nonzero hc)]
  multiplicative a b := by
    apply mul_left_cancel₀ (div_nonzero hc)
    have e := div_exp hc (a+b)
    rw [mul_add,Real.exp_add,← div_exp hc a,← div_exp hc b] at e
    linarith
  pos a := (Real.exp_pos _).trans_eq (div_exp hc a).symm
  affine := by
    intro p hp A B
    have e := he p hp A B
    simp only [readValue] at *
    unfold divided
    rw [e]
    ring

def linear (hx : shared X) {f : Table T → ℝ} (hf : Stable X f)
    (he : AffineRule X f) : Scale X where
  hx := hx
  f := f
  hf := hf
  p := id
  d := 0
  mono := strictMono_id
  zero := rfl
  one := rfl
  multiplicative a b := by simp
  pos a := by simp
  affine := he

theorem real_character [Fintype T] (hx : shared X) {f : Table T → ℝ} (hf : Stable X f)
    {c : ℝ} (hc : c ≠ 0) (he : AffineRule X (fun Y => Real.exp (c * f Y))) :
    ∃ F : System X → ℝ, (∀ A, 0 < F A) ∧ F 1 = 1 ∧
      (∀ A B, F (A*B) = F A * F B) ∧ (∀ A B, F (A+B) = F A + F B) ∧
      (∀ Y (hy : Y ∈ domain X), F (lift X Y hy) = Real.exp (c*f Y)) ∧
      ((∀ A B, reaches A B → F B ≤ F A) ∧ F (lift X X (domain_origin hx)) < 1 ∨
       (∀ A B, reaches A B → F A ≤ F B) ∧ 1 < F (lift X X (domain_origin hx))) := by
  let s := exponential hx hf hc he
  have e (Y : Table T) (hy : Y ∈ domain X) :
      H s (lift X Y hy) = Real.exp (c*f Y) :=
    (H_record s (⟨Y,hy⟩ : Laws X)).trans (div_exp hc _)
  refine ⟨H s,H_pos s,H_one s,H_prod s,H_sum s,e,?_⟩
  rw [e,hf.unit,mul_one]
  rcases hc.lt_or_gt with l|g
  · have v := Real.exp_lt_one_iff.mpr l
    exact .inl ⟨fun _ _ h => H_decreasing s (sub_neg.mpr v) h,v⟩
  have v := Real.one_lt_exp_iff.mpr g
  exact .inr ⟨fun _ _ h => H_increasing s (sub_pos.mpr v) h,v⟩

end RowTransform

#print axioms RowTransform.divided
#print axioms RowTransform.div_monotone
#print axioms RowTransform.div_nonzero
#print axioms RowTransform.div_exp
#print axioms RowTransform.exponential
#print axioms RowTransform.linear
#print axioms RowTransform.real_character
