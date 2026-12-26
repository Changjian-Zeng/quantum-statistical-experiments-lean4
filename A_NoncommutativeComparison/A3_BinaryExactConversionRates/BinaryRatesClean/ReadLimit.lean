import PacketRead

noncomputable section
namespace JointGrid
open Real Filter Topology

theorem read_limit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : ∀ η : ℝ, 0 < η → ∃ n : ℕ, 0 < n ∧ x^n ≤ exp (η*n) * y^n) :
    x ≤ y := by
  have cont : Continuous (fun η : ℝ => exp η * y) := by fun_prop
  have lim : Tendsto (fun η : ℝ => exp η * y) (𝓝[>] 0) (𝓝 y) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using cont.tendsto 0
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨n,hn,le⟩ := a η hη
  apply (pow_le_pow_iff_left₀ hx (mul_nonneg (exp_pos η).le hy) hn.ne').mp
  rwa [mul_pow,← exp_nat_mul,mul_comm (n:ℝ) η]

theorem log_factor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℕ) :
    x^a ≤ y^b ↔ (b:ℝ) * (-log y) ≤ a * (-log x) := by
  rw [← log_le_log_iff (pow_pos hx a) (pow_pos hy b),log_pow,log_pow,
    mul_neg,mul_neg,neg_le_neg_iff]

theorem rate_pair {r R : ℝ} (hr : 0 ≤ r) (lt : r < R) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ r*a < b ∧ (b:ℝ) < R*a := by
  have gap := sub_pos.mpr lt
  obtain ⟨a,ha⟩ := exists_nat_gt (1/(R-r))
  have ap : 0 < a := Nat.cast_pos.mp ((one_div_pos.mpr gap).trans ha)
  have e := (div_lt_iff₀ gap).mp ha
  refine ⟨a,⌊r*a⌋₊+1,ap,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg a))]

end JointGrid
#print axioms JointGrid.read_limit
#print axioms JointGrid.log_factor
#print axioms JointGrid.rate_pair
