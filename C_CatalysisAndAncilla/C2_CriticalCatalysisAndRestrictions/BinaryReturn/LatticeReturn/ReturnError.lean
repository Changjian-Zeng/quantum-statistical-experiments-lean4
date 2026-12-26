import LatticeReturn.ReturnWords

noncomputable section
namespace LatticeReturn.ReturnGrid
open Real

variable (E : Step) {J : ℝ}

private theorem min_exp_identity (a t v : ℝ) :
    min (exp (a+1/2*v)) (exp t * exp (a+-(1/2)*v)) =
      exp (a+t/2) * exp (-|v-t|/2) := by
  rw [← exp_add,← exp_add]
  rcases le_total t v with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr le),min_eq_right (exp_le_exp.mpr (by linarith))]
    congr 1
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr le),min_eq_left (exp_le_exp.mpr (by linarith))]
  congr 1
  ring

theorem risk_formula (h : E.G (1/2) = J) (n : ℕ) (L j : ℤ) :
    risk (word E (1/2) n L) (word E (-(1/2)) n L) j =
      exp (-(n:ℝ)*J+(j:ℝ)/2) / scale L * E.S n L j := by
  have term (i : Fin 2) :
      (∑ w : Fin n → E.I, min (word E (1/2) n L (w,i))
        (exp (j:ℝ) * word E (-(1/2)) n L (w,i))) =
      exp (-(n:ℝ)*J+(j:ℝ)/2) / scale L * E.W n (j - label L i) := by
    rw [Step.W,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hn : 0 ≤ (∏ k, E.p (w k)) / scale L :=
      (div_pos (Finset.prod_pos fun _ _ => E.pos _) (scale_pos L)).le
    rw [word_exp E _ h,word_exp E _ ((negative_partition E).trans h)]
    dsimp only
    rw [mul_left_comm (exp (j:ℝ)),← mul_min_of_nonneg _ _ hn,min_exp_identity,
      Int.cast_sub,show (E.value w : ℝ)+(label L i : ℝ)-j =
        E.value w - ((j:ℝ)-(label L i : ℝ)) by ring]
    ring
  rw [risk,Fintype.sum_prod_type,Finset.sum_comm,Fin.sum_univ_two,term,term,← mul_add]
  simp only [label,ite_true,one_ne_zero,ite_false,sub_neg_eq_add,Step.S]

variable {C D : Step}

theorem integer_risk (h : Contact C D J) {n m : ℕ} (hm : m ≤ n) {L : ℤ} (hl : 0 ≤ L)
    (cmp : ∀ j : ℤ, 0 ≤ j → j ≤ (m:ℤ)+L →
      C.S n L j ≤ exp (((n-m:ℕ):ℝ)*J) * D.S m L j) (j : ℤ) :
    risk (word C (1/2) n L) (word C (-(1/2)) n L) j ≤
      risk (word D (1/2) m L) (word D (-(1/2)) m L) j := by
  have factor (a : ℤ) :
      (risk (word C (1/2) n L) (word C (-(1/2)) n L) a ≤
         risk (word D (1/2) m L) (word D (-(1/2)) m L) a) ↔
        C.S n L a ≤ exp (((n-m:ℕ):ℝ)*J) * D.S m L a := by
    rw [risk_formula C h.left,risk_formula D h.right]
    have e : exp (-(m:ℝ)*J+(a:ℝ)/2) / scale L =
        exp (-(n:ℝ)*J+(a:ℝ)/2) / scale L * exp (((n-m:ℕ):ℝ)*J) := by
      rw [div_mul_eq_mul_div,← exp_add,Nat.cast_sub hm]
      congr 2
      ring
    rw [e,mul_assoc, mul_le_mul_iff_right₀ (div_pos (exp_pos _) (scale_pos _))]
  have pos (a : ℤ) (ha : 0 ≤ a) :
      C.S n L a ≤ exp (((n-m:ℕ):ℝ)*J) * D.S m L a := by
    rcases le_total a ((m:ℤ)+L) with le|le
    · exact cmp a ha le
    rw [← factor,outside D h.target m hl le]
    exact risk_bound (word_sum C n L) _ _
  rw [factor]
  rcases le_total 0 j with hj|hj
  · exact pos j hj
  have r := pos (-j) (by omega)
  rwa [reflect_pair,reflect_pair] at r

end LatticeReturn.ReturnGrid
