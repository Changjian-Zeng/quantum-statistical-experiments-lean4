import SpectralReturn.Products

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def eval (a b : Spec I) (f : ℝ → ℝ) := ∑ i, ∑ j, wt a b i j * f (posn a b i j)
def avg (E : Step) (q : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∑ w : Fin n → E.I, (∏ i, E.p (w i)) * f (q * (E.value w : ℝ))

def Chart (a b : Spec I) (E : Step) (q J : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, eval a b f = exp (-J) * ∑ i, E.p i * f (q * (E.l i : ℝ))

theorem eval_join (a b : Spec I) (c d : Spec O) (f : ℝ → ℝ) :
    eval (a.join c) (b.join d) f = eval c d (fun z => eval a b (fun t => f (t+z))) := by
  simp only [eval,Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (i : I) (j : I) =>
    ∑ l, wt (a.join c) (b.join d) (i,k) (j,l) * f (posn (a.join c) (b.join d) (i,k) (j,l)))]
  simp_rw [show ∀ j : I, (∑ i, ∑ l, wt (a.join c) (b.join d) (i,k) (j,l) *
    f (posn (a.join c) (b.join d) (i,k) (j,l))) = _ from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [wt_join,← mul_assoc, mul_comm (wt c d k l)]
  by_cases nz : wt a b i j * wt c d k l = 0
  · rw [nz,zero_mul,zero_mul]
  rw [posn_join _ _ _ _ _ _ _ _ nz]

theorem avg_succ (E : Step) (q : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    avg E q (n+1) f = ∑ i, E.p i * avg E q n (fun z => f (q * (E.l i : ℝ) + z)) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => E.I)),Fintype.sum_prod_type]
  simp only [Step.value,Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Int.cast_add,mul_add,Finset.mul_sum,mul_assoc]

theorem eval_succ (a b : Spec I) (n : ℕ) (f : ℝ → ℝ) :
    eval (a.power (n+1)) (b.power (n+1)) f =
      eval a b (fun x => eval (a.power n) (b.power n) (fun y => f (x+y))) := by
  have term (k : ℕ) (u v : Fin k → I) (g : ℝ → ℝ) :
      wt (a.power k) (b.power k) u v * g (posn (a.power k) (b.power k) u v) =
        (∏ i, wt a b (u i) (v i)) * g (∑ i, posn a b (u i) (v i)) := by
    rw [wt_power]
    by_cases nz : (∏ i, wt a b (u i) (v i)) = 0
    · rw [nz,zero_mul,zero_mul]
    rw [posn_power _ _ _ _ _ nz]
  let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
  unfold eval
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have t (u : Fin n → I) := Equiv.sum_comp e (fun v =>
    wt (a.power (n+1)) (b.power (n+1)) (e (i,u)) v *
    f (posn (a.power (n+1)) (b.power (n+1)) (e (i,u)) v))
  simp_rw [← t,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have s (j : I) (u v : Fin n → I) := term n u v (fun y => f (posn a b i j + y))
  simp only [term,s,e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Finset.mul_sum,mul_assoc]

theorem Chart.power {a b : Spec I} {E : Step} {q J : ℝ} (c : Chart a b E q J)
    (n : ℕ) (f : ℝ → ℝ) :
    eval (a.power n) (b.power n) f = exp (-((n:ℝ)*J)) * avg E q n f := by
  induction n generalizing f with
  | zero =>
    simp [eval,avg,Step.value,wt_power,show ∀ u v, posn (a.power 0) (b.power 0) u v = 0 by
      intros; simp [posn,Spec.power,QuantumCommon.law]]
  | succ n ih =>
    rw [eval_succ,c,avg_succ,Nat.cast_succ,show -(((n:ℝ)+1)*J) = -J + -((n:ℝ)*J) by ring,exp_add]
    simp only [ih,Finset.mul_sum,mul_assoc]
    simp only [mul_left_comm]

end SpectralReturn
