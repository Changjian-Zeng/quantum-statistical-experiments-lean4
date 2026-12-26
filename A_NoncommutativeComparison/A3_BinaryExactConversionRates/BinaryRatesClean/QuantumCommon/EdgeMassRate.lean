import QuantumCommon.EdgeMass
import QuantumCommon.EdgeRate

/-! At any fixed nontrivial geometric mass sequence, both directions
can have any common rate from zero to one. No dimension growth or
limiting perturbation of a state is required. -/
namespace QuantumCommon
open Real

def crossRateLaw (x y a : ℝ) : Prop :=
  (∀ n m, (plainBlocks (crossPair x y) (crossPair y x) n m ↔ (m:ℝ) ≤ a*n) ∧
    (sharedBlocks (crossPair x y) (crossPair y x) n m ↔ (m:ℝ) ≤ a*n)) ∧
  IsGreatest (eventualRates (plainBlocks (crossPair x y) (crossPair y x))) a ∧
  IsGreatest (eventualRates (sharedBlocks (crossPair x y) (crossPair y x))) a

private theorem edge_swap_law {x y a : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (h : min y x < 1) (e : crossSlope x y y x = a) : crossRateLaw x y a := by
  rw [← e]
  exact ⟨cross_linear hx hy hy hx h,cross_rate_max hx hy hy hx h⟩

private theorem edge_swapped_slopes {x r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hrx : r ≤ x) :
    crossSlope x r r x = log x / log r ∧ crossSlope r x x r = log x / log r := by
  unfold crossSlope
  rcases hx.2.eq_or_lt with e | e
  · simp [e,hr.2.ne]
  have h := Real.log_le_log hr.1 hrx
  have h₁ : log x / log r ≤ 1 := (div_le_iff_of_neg (log_neg hr.1 hr.2)).mpr (by rwa [one_mul])
  have h₂ : 1 ≤ log r / log x := (le_div_iff_of_neg (log_neg hx.1 e)).mpr (by rwa [one_mul])
  simp only [ite_eq_right hr.2.ne,ite_eq_right e.ne]
  exact ⟨min_eq_left (h₁.trans h₂),min_eq_right (h₁.trans h₂)⟩

theorem cross_mass_rate {r a : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    let x := exp (a * log r)
    x ∈ Set.Ioc (0:ℝ) 1 ∧
    (∀ n : ℕ, maximalMass (crossLeft x) (crossRight r) n = r^n ∧
      maximalMass (crossLeft r) (crossRight x) n = r^n) ∧
    crossRateLaw x r a ∧ crossRateLaw r x a := by
  let x := exp (a * log r)
  have hl := log_neg hr.1 hr.2
  have hx : x ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.1 hl.le)⟩
  have hrx : r ≤ x := by
    calc
      r = exp (1 * log r) := by rw [one_mul,exp_log hr.1]
      _ ≤ x := exp_le_exp.mpr (mul_le_mul_of_nonpos_right ha.2 hl.le)
  have hy : r ∈ Set.Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
  obtain ⟨ef,eb⟩ := edge_swapped_slopes hr hx hrx
  have he : log x / log r = a := by rw [show x = exp (a * log r) from rfl,log_exp,
    mul_div_cancel_right₀ _ hl.ne]
  refine ⟨hx,?_,edge_swap_law hx hy ((min_le_left _ _).trans_lt hr.2) (ef.trans he),
    edge_swap_law hy hx ((min_le_right _ _).trans_lt hr.2) (eb.trans he)⟩
  intro n
  have hxn : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hrn : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2.le⟩
  have hm := pow_le_pow_left₀ hr.1.le hrx n
  exact ⟨(cross_mass hxn hrn n).trans (min_eq_right hm),
    (cross_mass hrn hxn n).trans (min_eq_left hm)⟩

end QuantumCommon
