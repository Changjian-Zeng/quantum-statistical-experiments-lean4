import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consecutive input lengths with linear and square-root scalar costs
at the irrational slope sqrt(2). -/
namespace QuantumCommon
open Real
set_option maxHeartbeats 1800000

private theorem pell_pair (N : ℕ) :
    ∃ i m : ℕ, N < i ∧ i ≤ m ∧ (m:ℝ)^2+1 = 2*(i:ℝ)^2 := by
  induction N with
  | zero => exact ⟨1,1,by decide,le_rfl,by norm_num⟩
  | succ N ih =>
    obtain ⟨i,m,hi,hm,he⟩ := ih
    refine ⟨3*i+2*m,4*i+3*m,by omega,by omega,?_⟩
    push_cast
    linarith only [he]

theorem scale_pell_adjacent (N : ℕ) :
    ∃ i : ℕ, N < i ∧ 0 < i ∧
      (let m := ⌊√(2:ℝ)*(i:ℝ)⌋₊
      0 < m ∧ 0 < √(2:ℝ)*i-m ∧ √(2:ℝ)*i-m ≤ 1 ∧
      (i:ℝ) ≤ √((m:ℝ)/(√(2:ℝ)*i-m)) ∧ √((m:ℝ)/(√(2:ℝ)*i-m)) ≤ 2*i) ∧
      (let i := i+1; let m := ⌊√(2:ℝ)*(i:ℝ)⌋₊; 0 < m ∧ 0 < √(2:ℝ)*i-m ∧ √(2:ℝ)*i-m ≤ 1 ∧
      √(i:ℝ) ≤ √((m:ℝ)/(√(2:ℝ)*i-m)) ∧ √((m:ℝ)/(√(2:ℝ)*i-m)) ≤ 3*√(i:ℝ)) := by
  obtain ⟨i,m,hN,him,he⟩ := pell_pair N
  have hi : 0 < i := by omega
  have hm : 0 < m := by omega
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ) ≤ m := by exact_mod_cast him
  have h₃ := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h₄ : 4/3 < √(2:ℝ) := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have h₅ : √(2:ℝ) < 3/2 := by nlinarith
  let a := √(2:ℝ)*i
  have ha : (i:ℝ) < a := by unfold a; nlinarith
  have hsq : a^2 = 2*(i:ℝ)^2 := by unfold a; rw [mul_pow,h₃]
  have hfactor : (a-m)*(a+m) = 1 := by nlinarith only [hsq,he]
  have hpos : 0 < a-m := pos_of_mul_pos_left (by rw [hfactor]; norm_num) (by linarith)
  have hhalf : a-m < 1/2 := by
    have h : 2 < a+m := by linarith
    nlinarith only [hfactor,mul_lt_mul_of_pos_left h hpos]
  have hfloor : ⌊√(2:ℝ)*(i:ℝ)⌋₊ = m :=
    (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ √(2:ℝ)*i)).mpr
      (show (m:ℝ) ≤ a ∧ a < m+1 from ⟨by linarith,by linarith⟩)
  have hratio : (m:ℝ)/(a-m) = m*(a+m) := by
    rw [div_eq_iff hpos.ne',mul_assoc,mul_comm (a+m),hfactor,mul_one]
  have hnext : 1/3 < √(2:ℝ)*((i:ℝ)+1) - ((m:ℝ)+1) := by
    rw [mul_add,mul_one]
    change 1/3 < a+√(2:ℝ)-(m+1)
    linarith
  have hsmall : √(2:ℝ)*((i:ℝ)+1) - ((m:ℝ)+1) < 1 := by
    rw [mul_add,mul_one]
    change a+√(2:ℝ)-(m+1) < 1
    linarith
  have hfloor' : ⌊√(2:ℝ)*((i+1:ℕ):ℝ)⌋₊ = m+1 := by
    apply (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ √(2:ℝ)*((i+1:ℕ):ℝ))).mpr
    push_cast
    constructor <;> linarith
  refine ⟨i,hN,hi,?_,?_⟩
  · dsimp only
    rw [hfloor]
    refine ⟨hm,hpos,show a-m ≤ 1 by linarith,?_,?_⟩
    · change (i:ℝ) ≤ √((m:ℝ)/(a-m))
      rw [hratio]
      rw [Real.le_sqrt (Nat.cast_nonneg i)
        (show (0:ℝ) ≤ m*(a+m) from mul_nonneg (Nat.cast_nonneg m) (by linarith))]
      rw [sq]
      exact mul_le_mul h₂ (by linarith) (Nat.cast_nonneg i) (Nat.cast_nonneg m)
    · change √((m:ℝ)/(a-m)) ≤ 2*i
      rw [hratio]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith only [hsq,he,sq_nonneg (a-m)]⟩
  · dsimp only
    rw [hfloor']
    refine ⟨by omega,?_⟩
    push_cast
    have hp : 0 < √(2:ℝ)*((i:ℝ)+1) - ((m:ℝ)+1) := by linarith
    refine ⟨hp,hsmall.le,Real.sqrt_le_sqrt ?_,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    · rw [le_div_iff₀ hp]
      nlinarith only [h₂,mul_le_mul_of_nonneg_left hsmall.le (by positivity : 0 ≤ (i:ℝ)+1)]
    · rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ i+1),div_le_iff₀ hp]
      have hma : (m:ℝ) ≤ 2*i := by nlinarith only [he,h₁,Nat.cast_nonneg (α := ℝ) m]
      linarith only [hma,h₁,mul_le_mul_of_nonneg_left hnext.le (by positivity : (0:ℝ) ≤ 3^2*(i+1:ℝ))]

theorem scale_pell_large (N : ℕ) :
    ∃ i : ℕ, N < i ∧ 0 < i ∧ let m := ⌊√(2:ℝ)*(i:ℝ)⌋₊
      0 < m ∧ 0 < √(2:ℝ)*i-m ∧ √(2:ℝ)*i-m ≤ 1 ∧
      (i:ℝ) ≤ √((m:ℝ)/(√(2:ℝ)*i-m)) ∧ √((m:ℝ)/(√(2:ℝ)*i-m)) ≤ 2*i := by
  obtain ⟨i,hN,hi,h,_⟩ := scale_pell_adjacent N
  exact ⟨i,hN,hi,h⟩

theorem scale_pell_small (N : ℕ) :
    ∃ i : ℕ, N < i ∧ 0 < i ∧ let m := ⌊√(2:ℝ)*(i:ℝ)⌋₊
      0 < m ∧ 0 < √(2:ℝ)*i-m ∧ √(2:ℝ)*i-m ≤ 1 ∧
      √(i:ℝ) ≤ √((m:ℝ)/(√(2:ℝ)*i-m)) ∧ √((m:ℝ)/(√(2:ℝ)*i-m)) ≤ 3*√(i:ℝ) := by
  obtain ⟨i,hN,hi,_,h⟩ := scale_pell_adjacent N
  exact ⟨i+1,by omega,by omega,h⟩

end QuantumCommon
