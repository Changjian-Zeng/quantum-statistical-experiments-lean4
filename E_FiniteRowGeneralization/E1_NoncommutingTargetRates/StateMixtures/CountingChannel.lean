import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace StateMixtures

def countInput : Fin 3 → ℝ := ![0, 1/3, 2/3]

def countOutput : Fin 3 → ℝ := ![0, 1/10, 3/20]

theorem countInput_mem (i : Fin 3) : countInput i ∈ Set.Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [Set.mem_Icc,countInput]

theorem countOutput_mem (i : Fin 3) : countOutput i ∈ Set.Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [Set.mem_Icc,countOutput]

def binMass (n : ℕ) (p : ℝ) (j : Fin (n+1)) : ℝ :=
  (n.choose j.val : ℝ) * p ^ j.val * (1-p) ^ (n-j.val)

theorem binMass_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (j : Fin (n+1)) :
    0 ≤ binMass n p j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

theorem binMass_sum (n : ℕ) (p : ℝ) : ∑ j, binMass n p j = 1 := by
  have eq := add_pow p (1-p) n
  rw [Finset.sum_range,add_sub_cancel,one_pow] at eq
  refine Eq.trans ?_ eq.symm
  exact Finset.sum_congr rfl fun j _ => by unfold binMass; ring

/-- Rows are input counts, columns are output counts. -/
def countKernel : Fin 3 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0],
    ![3049/6400, 3105/6400, 243/6400, 3/6400],
    ![5243/8000, 1971/8000, 729/8000, 57/8000]]

theorem countKernel_nonneg (k : Fin 3) (j : Fin 4) : 0 ≤ countKernel k j := by
  fin_cases k <;> fin_cases j <;> norm_num [countKernel]

theorem countKernel_sum (k : Fin 3) : ∑ j, countKernel k j = 1 := by
  fin_cases k <;> norm_num [Fin.sum_univ_four,countKernel]

theorem countKernel_exact (i : Fin 3) (j : Fin 4) :
    ∑ k : Fin 3, binMass 2 (countInput i) k * countKernel k j =
      binMass 3 (countOutput i) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three,countInput,countOutput,binMass,countKernel,Nat.choose]

def countBits {n : ℕ} (x : Fin n → Bool) : Fin (n+1) :=
  ⟨∑ i, (x i).toNat, Nat.lt_succ_of_le (by
    calc
      _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases x i <;> decide
      _ = n := by simp)⟩

def coinMass {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i then p else 1 - p

theorem coinMass_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Fin n → Bool) :
    0 ≤ coinMass p x := by
  unfold coinMass
  refine Finset.prod_nonneg fun _ _ => ?_
  split
  · exact hp.1
  · exact sub_nonneg.mpr hp.2

theorem coinMass_sum (n : ℕ) (p : ℝ) : ∑ x : Fin n → Bool, coinMass p x = 1 := by
  unfold coinMass
  rw [← Fintype.sum_pow (fun b : Bool => if b then p else 1-p)]
  simp

/-- The conditional law is uniform on the words with a given number of ones. -/
def wordKernel (x : Fin 2 → Bool) (y : Fin 3 → Bool) : ℝ :=
  countKernel (countBits x) (countBits y) / (Nat.choose 3 (countBits y).val : ℝ)

def pairWords : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun x := ![x.1,x.2]
  invFun x := (x 0,x 1)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def tripleWords : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun y := ![y.1,y.2.1,y.2.2]
  invFun y := (y 0,y 1,y 2)
  left_inv _ := rfl
  right_inv y := by funext i; fin_cases i <;> rfl

theorem pairWords_apply (a b : Bool) : pairWords (a,b) = ![a,b] := rfl

theorem tripleWords_apply (a b c : Bool) : tripleWords (a,b,c) = ![a,b,c] := rfl

theorem pair_count_sum (p : ℝ) (f : Fin 3 → ℝ) :
    ∑ x : Fin 2 → Bool, coinMass p x * f (countBits x) =
      ∑ k : Fin 3, binMass 2 p k * f k := by
  rw [← pairWords.sum_comp]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,pairWords_apply,coinMass,countBits,
    Fin.prod_univ_two,Fin.sum_univ_two,Fin.sum_univ_three,binMass,Nat.choose]
  ring

theorem triple_count_sum (f : Fin 4 → ℝ) :
    ∑ y : Fin 3 → Bool, f (countBits y) / (Nat.choose 3 (countBits y).val : ℝ) =
      ∑ j, f j := by
  rw [← tripleWords.sum_comp]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,tripleWords_apply,countBits,
    Fin.sum_univ_three,Fin.sum_univ_four,Nat.choose]
  ring

theorem triple_count_mass (p : ℝ) (y : Fin 3 → Bool) :
    binMass 3 p (countBits y) / (Nat.choose 3 (countBits y).val : ℝ) = coinMass p y := by
  obtain ⟨⟨a,b,c⟩,rfl⟩ := tripleWords.surjective y
  cases a <;> cases b <;> cases c <;>
    norm_num [tripleWords_apply,countBits,Fin.sum_univ_three,binMass,Nat.choose,
      coinMass,Fin.prod_univ_three] <;> ring

theorem wordKernel_nonneg (x : Fin 2 → Bool) (y : Fin 3 → Bool) : 0 ≤ wordKernel x y :=
  div_nonneg (countKernel_nonneg _ _) (Nat.cast_nonneg _)

theorem wordKernel_sum (x : Fin 2 → Bool) : ∑ y, wordKernel x y = 1 :=
  (triple_count_sum (countKernel (countBits x))).trans (countKernel_sum _)

theorem wordKernel_exact (i : Fin 3) (y : Fin 3 → Bool) :
    ∑ x : Fin 2 → Bool, coinMass (countInput i) x * wordKernel x y =
      coinMass (countOutput i) y := by
  simp only [wordKernel,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  rw [pair_count_sum (countInput i) (fun k => countKernel k (countBits y)),
    countKernel_exact,← div_eq_mul_inv,triple_count_mass]

/-- One channel works for all three experiments simultaneously. -/
theorem two_to_three :
    ∃ K : (Fin 2 → Bool) → (Fin 3 → Bool) → ℝ,
      (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      ∀ i y, ∑ x, coinMass (countInput i) x * K x y = coinMass (countOutput i) y :=
  ⟨wordKernel,wordKernel_nonneg,wordKernel_sum,wordKernel_exact⟩

end StateMixtures
