import GrowthLimit

noncomputable section
namespace CongruentForms
open Real

theorem growth_sum {I : Type} [Fintype I] {D B M x : ℝ} {a : I → ℝ}
    (hd : 0 < D) (hb : 0 ≤ B) (hm : 0 ≤ M) (card : (Fintype.card I : ℝ) ≤ M)
    (e : x ≤ (Fintype.card I : ℝ)^D * ∑ i, a i) (le : ∀ i, a i ≤ B) :
    x ≤ M^(D+1) * B := by
  have su : ∑ i, a i ≤ M * B := by
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)) ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card hb
  rw [rpow_add_of_nonneg hm hd.le zero_le_one,rpow_one,mul_assoc]
  exact e.trans ((mul_le_mul_of_nonneg_left su (rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow (Nat.cast_nonneg _) card hd.le) (mul_nonneg hm hb)))

theorem growth_combine {n k : ℕ} {D A y : ℝ} (hy : 0 ≤ y) :
    (((n:ℝ)+1)^k : ℝ)^(D+1) * (((n:ℝ)+1)^A * (y^n)^D) =
      ((n:ℝ)+1)^((k:ℝ)*(D+1)+A) * (y^D)^n := by
  have p : 0 < (n:ℝ)+1 := by positivity
  rw [rpow_add p,rpow_natCast_mul p.le,← rpow_natCast_mul hy,
    mul_comm (n:ℝ) D,rpow_mul_natCast hy,mul_assoc]

end CongruentForms
#print axioms CongruentForms.growth_sum
#print axioms CongruentForms.growth_combine
