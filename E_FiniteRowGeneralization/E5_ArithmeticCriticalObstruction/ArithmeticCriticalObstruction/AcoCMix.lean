import AcoCRow

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {p q : ℕ} {u v : ℝ}

def catKeep (x : Carrier q) : ℝ := if x.1 = special then gamma else 0

def catProb (x : Carrier q) (s : Bool) : ℝ := if s then catKeep x else 1-catKeep x

def catTag (s a : Bool) : Bool := if s then false else a

def catPlan (hp : p < q) (x y : Carrier q) (s : Bool) : ℝ :=
  if x = catSwap hp y then catProb y s else 0

theorem cat_plan_nonneg (hp : p < q) (x y : Carrier q) (s : Bool) : 0 ≤ catPlan hp x y s := by
  obtain ⟨ha,hb⟩ := retain_bounds
  unfold catPlan catProb catKeep
  split_ifs <;> linarith

theorem cat_plan_total (hp : p < q) (x : Carrier q) :
    ∑ y, ∑ s, catPlan hp x y s = 1 := by
  rw [sum_eq_single_of_mem (catSwap hp x) (mem_univ _)]
  · simp [catPlan,cat_swap_twice,catProb]
  intro y _ hy
  have hn : x ≠ catSwap hp y := by
    intro h
    rw [h,cat_swap_twice] at hy
    contradiction
  simp [catPlan,hn]

theorem cat_amp_swap (hp : p < q) (y : Carrier q) :
    catKeep y * amp false (catSwap hp y).1 = amp true y.1 := by
  by_cases h : y.1 = special
  · obtain ⟨b,i⟩ := y
    change b = special at h
    rw [h,cat_swap_special]
    simp [catKeep,amp,cat_pair_not hp i]
    ring
  simp [catKeep,amp,h]

theorem cat_mix (hp : p < q) (y : Carrier q) (a b : Bool) (c : ℂ) :
    (∑ s, (catProb y s : ℂ) * (if catTag s a = catTag s b then
      chip (amp false (catSwap hp y).1) a b * c else 0)) = chip (amp true y.1) a b * c := by
  by_cases h : a = b
  · simp [catProb,chip,h]
    ring
  simp [catProb,catTag,chip,h,← cat_amp_swap hp y,mul_assoc]

end ArithmeticCriticalObstruction

