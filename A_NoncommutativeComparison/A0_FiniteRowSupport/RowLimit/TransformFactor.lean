import TransformGain

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

theorem slope_eq {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (upper : ∀ m n : ℕ, m*a ≤ n → m*b ≤ n*c)
    (lower : ∀ m n : ℕ, n ≤ m*a → n*c ≤ m*b) : b = c*a := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨m,hm⟩ := exists_nat_gt (c / (b-c*a))
    have u := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
    have e := upper m (⌊(m:ℝ)*a⌋₊+1) (by push_cast; exact (Nat.lt_floor_add_one _).le)
    push_cast at e
    linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) ha)) hc]
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt (c / (c*a-b))
  have u := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
  have e := lower m _ (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) ha))
  linarith [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((m:ℝ)*a)).le hc]

theorem total_pow {A : System X} (h : totalMass A = 1) (n : ℕ) :
    totalMass (A^n) = 1 := by
  induction n with
  | zero => rw [pow_zero,total_one]
  | succ n ih => rw [pow_succ,total_prod,h,ih,one_mul]

variable [Fintype T] (s : Scale X)

theorem val_power (hd : s.d = 0) (A : System X) (n : ℕ) :
    V s (A^n) = n * V s A := by
  induction n with
  | zero => rw [pow_zero,val_one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,val_prod,hd,ih]
    push_cast
    ring

theorem delta_power (hd : s.d = 0) (A B : System X) {Z : System X} (hz : totalMass Z = 1)
    (n : ℕ) : delta s A B (Z^n) = n * delta s A B Z := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    rw [pow_succ,delta_product s A B (total_pow hz _) hz,ih,J,hd]
    push_cast
    ring

theorem factor (A B : System X) {Z : System X} (hz : totalMass Z = 1) :
    delta s A B Z = influence s A B * V s Z := by
  by_cases h : s.d = 0
  · refine slope_eq (val_nonneg s Z) (delta_pos s A B (unit_total s)) ?_ ?_
    · intro m n hm
      have e := delta_mono s A B (total_pow hz m) (total_pow (unit_total s) n)
        (by rw [val_power s h,val_power s h,val_source,mul_one]; exact hm)
      rwa [delta_power s h A B hz,delta_power s h A B (unit_total s)] at e
    intro m n hm
    have e := delta_mono s A B (total_pow (unit_total s) n) (total_pow hz m)
      (by rw [val_power s h,val_power s h,val_source,mul_one]; exact hm)
    rwa [delta_power s h A B hz,delta_power s h A B (unit_total s)] at e
  exact delta_exponential s h A B hz

end RowTransform

#print axioms RowTransform.slope_eq
#print axioms RowTransform.total_pow
#print axioms RowTransform.val_power
#print axioms RowTransform.delta_power
#print axioms RowTransform.factor
