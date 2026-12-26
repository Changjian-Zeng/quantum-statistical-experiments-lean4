import SpectralReturn.Law

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn QuantumCommon FlagCriteria.Radius BlockDiagMemory
open scoped Kronecker
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

private theorem scalar_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a^2*(c^2*b^2)/(a^2+c^2*b^2) = c * (a*b) * (1 / (a/(c*b)+c*b/a)) := by
  field_simp

theorem harmonic_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℝ) :
    x*(exp s*y)/(x+exp s*y) =
    exp (s/2) * (√x*√y) * psi (log x-log y-s) := by
  rcases hx.eq_or_lt with h|x₁
  · simp [← h]
  rcases hy.eq_or_lt with h|y₁
  · simp [← h]
  let a := exp (log x/2)
  let b := exp (log y/2)
  let c := exp (s/2)
  have xa : a^2 = x := by rw [sq,← exp_add,add_halves,exp_log x₁]
  have yb : b^2 = y := by rw [sq,← exp_add,add_halves,exp_log y₁]
  have sc : c^2 = exp s := by rw [sq,← exp_add,add_halves]
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hc : 0 < c := exp_pos _
  rw [psi,show (log x-log y-s)/2 = (log x/2 - (s/2 + log y/2)) by ring,
    neg_sub,exp_sub,exp_sub,exp_add,show √x = a from xa ▸ sqrt_sq ha.le,
    show √y = b from yb ▸ sqrt_sq hb.le]
  conv_lhs => rw [← xa,← yb,← sc]
  exact scalar_eq ha hb hc

theorem harmonic_eval (a b : Spec I) (s : ℝ) :
    harm a b (exp s) = exp (s/2) * eval a b (fun t => psi (t-s)) := by
  simp only [harm,eval,posn,wt,harmonic_scalar (a.nn _) (b.nn _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Chart.expand {a b : Spec I} {E : Step} {q J : ℝ} (c : Chart a b E q J)
    (n : ℕ) (u v : Spec O) (s : ℝ) :
    harm ((a.power n).join u) ((b.power n).join v) (exp s) =
    exp (s/2) * (exp (-((n:ℝ)*J)) * eval u v (fun t => smooth E q n (t-s))) := by
  rw [harmonic_eval,eval_join]
  simp only [c.power]
  simp only [eval,avg,smooth,Finset.mul_sum,add_sub_assoc]
  simp only [mul_left_comm]

theorem eval_linear (u v : Spec O) (f g : ℝ → ℝ) (s t : ℝ) :
    eval u v (fun x => s * (t * f x - g x)) = s * (t * eval u v f - eval u v g) := by
  simp only [eval,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gap_of_harm {a b : Spec I} {c e : Spec O} {C D : Step} {q J : ℝ}
    (hc : Chart a b C q J) (hd : Chart c e D q J)
    {r n d : ℕ} (hn : d ≤ n) (u v : Spec (Fin r)) (s : ℝ)
    (cmp : harm ((a.power n).join u) ((b.power n).join v) (exp s) ≤
      harm ((c.power (n-d)).join u) ((e.power (n-d)).join v) (exp s)) :
    eval u v (fun t => gap C D q J d n (t-s)) ≤ 0 := by
  rw [hc.expand,hd.expand] at cmp
  have h := (mul_le_mul_iff_right₀ (exp_pos _)).mp cmp
  rw [show -((n:ℝ)*J) = -(((n-d:ℕ):ℝ)*J) + -((d:ℝ)*J) by
        rw [Nat.cast_sub hn]; ring,exp_add,mul_assoc] at h
  have g := (mul_le_mul_iff_right₀ (exp_pos _)).mp h
  rw [show (fun t => gap C D q J d n (t-s)) =
      (fun t => √(n:ℝ)*(exp (-((d:ℝ)*J)) * smooth C q n (t-s) - smooth D q (n-d) (t-s)))
      from rfl,eval_linear u v (fun t => smooth C q n (t-s)) (fun t => smooth D q (n-d) (t-s))]
  exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (sub_nonpos.mpr g)

end SpectralReturn
