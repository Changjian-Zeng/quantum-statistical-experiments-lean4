import SymmetricReturn.Core

noncomputable section
namespace SymmetricReturn
open LatticeReturn LatticeReturn.ReturnGrid Real QuantumCommon

namespace Plain
variable {C D : Step} {J : ℝ}

def distribution (E : Step) (n : ℕ) (t : ℝ) : PowerMajorization.Law (Fin n → E.I) where
  val := QuantumCommon.law (E.prob t) n
  nonneg := law_nonneg _ _ (fun i => (E.prob_pos t i).le)
  total := law_sum _ _ (E.prob_sum t)

def pair (E : Step) (n : ℕ) : PowerMajorization.BinaryClassicalExp (Fin n → E.I) :=
  ⟨distribution E n (-(1/2)),distribution E n (1/2)⟩

theorem risk_word (E : Step) (n : ℕ) (t : ℝ) :
    PowerMajorization.overlap (PowerMajorization.law (pair E n)) t =
      risk (word E (1/2) n 0) (word E (-(1/2)) n 0) t := by
  rw [PowerMajorization.overlap_law,risk,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  let p := QuantumCommon.law (E.prob (1/2)) n w
  let q := QuantumCommon.law (E.prob (-(1/2))) n w
  have e (s : ℝ) (i : Fin 2) : word E s n 0 (w,i) =
      QuantumCommon.law (E.prob s) n w * (1/2) := by
    norm_num [word,label,scale,QuantumCommon.law]
  rw [Fin.sum_univ_two,e,e,e,e,← mul_assoc,← min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  change min (exp t * q) p = min p (exp t * q) * (1/2) + min p (exp t * q) * (1/2)
  rw [min_comm]
  ring

theorem convert (n m : ℕ) :
    plainBlocks C.diagonal D.diagonal n m ↔ PowerMajorization.Converts (pair C n) (pair D m) := by
  unfold Step.diagonal
  rw [RowLists.stochastic_eq,RowLists.stochastic]
  constructor
  · rintro ⟨K,hk,hs,h⟩
    refine ⟨⟨fun i j => K j i,fun i j => hk j i,hs⟩,fun j => ?_,fun j => ?_⟩
    · refine Eq.trans ?_ (h 1 j)
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Eq.trans ?_ (h 0 j)
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rintro ⟨K,hq,hp⟩
    refine ⟨fun j i => K.entry i j,fun j i => K.nonneg i j,K.rows,fun i j => ?_⟩
    simp only [mul_comm (K.entry _ _)]
    fin_cases i
    · exact hp j
    exact hq j

theorem criterion (h : Contact C D J) {n m : ℕ} (hm : m ≤ n) :
    plainBlocks C.diagonal D.diagonal n m ↔
      ∀ j : ℤ, 0 ≤ j → j ≤ (m:ℤ) → C.S n 0 j ≤ exp (((n-m:ℕ):ℝ)*J) * D.S m 0 j := by
  rw [convert,PowerMajorization.blackwell]
  simp only [risk_word]
  constructor
  · intro le j _ _
    have e := le j
    rw [risk_formula C h.left,risk_formula D h.right] at e
    have f : exp (-(m:ℝ)*J+(j:ℝ)/2) / scale 0 =
        exp (-(n:ℝ)*J+(j:ℝ)/2) / scale 0 * exp (((n-m:ℕ):ℝ)*J) := by
      rw [div_mul_eq_mul_div,← exp_add,Nat.cast_sub hm]
      congr 2
      ring
    rw [f,mul_assoc,mul_le_mul_iff_right₀ (div_pos (exp_pos _) (scale_pos _))] at e
    exact e
  · intro le
    exact all_real (chart C n 0) (chart D m 0) (integer_risk h hm (le_refl 0)
      (fun j hj hj' => le j hj (by simpa using hj')))

end Plain
end SymmetricReturn
