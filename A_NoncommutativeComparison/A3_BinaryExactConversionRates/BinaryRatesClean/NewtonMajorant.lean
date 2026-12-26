import ReadingConclusion

noncomputable section
namespace CongruentForms
set_option maxHeartbeats 400000

def ladder (d n : ℕ) : ℝ := ((n+d).choose d : ℝ)

theorem ladder_zero (d : ℕ) : ladder d 0 = 1 := by
  simp [ladder]

theorem ladder_nonneg (d n : ℕ) : 0 ≤ ladder d n := Nat.cast_nonneg _

theorem ladder_next (d n : ℕ) :
    ((n:ℝ)+1) * ladder d (n+1) = ((n:ℝ)+d+1) * ladder d n := by
  have e := (Nat.choose_mul_succ_eq (n+d) d).symm
  rw [show n+d+1-d = n+1 by omega, mul_comm, mul_comm _ (n+d+1)] at e
  unfold ladder
  rw [show n+1+d = n+d+1 by omega]
  exact_mod_cast e

theorem ladder_step (d n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (d:ℝ)*ladder d (n-k)) ≤ ((n:ℝ)+1) * ladder d (n+1) := by
  induction n with
  | zero =>
    rw [ladder_next]
    simp [ladder_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ',ladder_next]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ]
    linarith only [ih, ladder_nonneg d (n+1)]

theorem ladder_bound (d n : ℕ) : ladder d n ≤ ((n:ℝ)+1)^d := by
  induction d with
  | zero => simp [ladder]
  | succ d ih =>
    have e : ladder (d+1) n * ((d:ℝ)+1) = ((n:ℝ)+d+1) * ladder d n := by
      unfold ladder
      rw [← Nat.add_assoc]
      exact_mod_cast (Nat.add_one_mul_choose_eq (n+d) d).symm
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)+1)
    rw [e,pow_succ]
    calc
      _ ≤ ((n:ℝ)+d+1) * ((n:ℝ)+1)^d := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (((n:ℝ)+1) * (d+1)) * ((n:ℝ)+1)^d :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring

end CongruentForms
#print axioms CongruentForms.ladder
#print axioms CongruentForms.ladder_zero
#print axioms CongruentForms.ladder_nonneg
#print axioms CongruentForms.ladder_next
#print axioms CongruentForms.ladder_step
#print axioms CongruentForms.ladder_bound
