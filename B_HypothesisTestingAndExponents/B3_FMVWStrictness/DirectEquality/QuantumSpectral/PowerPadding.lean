import QuantumSpectral.AbsorbPowers

namespace QuantumSpectral
open Filter
open scoped Topology

private theorem common_base {I : Type} [Fintype I] (n : ℕ)
    (u : I → ℝ) (hu : ∀ i, u i < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ i, u i < q^n := by
  have large : ∀ᶠ q : ℝ in 𝓝[<] 1, ∀ i, u i < q^n := by
    apply eventually_all.mpr
    intro i
    have lim : Tendsto (fun q : ℝ => q^n) (𝓝[<] 1) (𝓝 (1^n)) :=
      (continuousAt_id.pow n).continuousWithinAt
    exact lim.eventually_const_lt (by simpa using hu i)
  have pos : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q :=
    (Ioi_mem_nhds zero_lt_one) |> mem_nhdsWithin_of_mem_nhds
  have small : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  exact (pos.and (small.and large)).exists

private theorem padding_bound {q u v : ℝ} {n : ℕ} (N : ℕ) (hn : 0 < n)
    (hq : 0 < q) (hu : 0 ≤ u) (hu' : u < q^n) (hv : 0 ≤ v) :
    u^(N/n) * v^(N%n) ≤ (max 1 (v/q))^n * q^N := by
  let C := max 1 (v/q)
  have hp : 1 ≤ C := le_max_left _ _
  have he : v ≤ C * q := (div_le_iff₀ hq).mp (le_max_right _ _)
  calc
    _ ≤ (q^n)^(N/n) * (C*q)^(N%n) :=
      mul_le_mul (pow_le_pow_left₀ hu hu'.le _) (pow_le_pow_left₀ hv he _)
        (pow_nonneg hv _) (by positivity)
    _ = C^(N%n) * q^N := by
      rw [mul_pow, mul_left_comm, ← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≤ C^n * q^N := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp (Nat.mod_lt N hn).le) (by positivity)

/-- A strict contraction on each full block survives an arbitrary bounded remainder. -/
theorem padded_decay {I : Type} [Fintype I] (n : ℕ) (hn : 0 < n)
    (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i < 1) (hv : ∀ i, 0 ≤ v i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      scale ε N * (∑ i, (u i)^(N/n) * (v i)^(N%n)) < 1 := by
  obtain ⟨q,hq,h1,hmax⟩ := common_base n u hu'
  let C := ∑ i, (max 1 (v i/q))^n
  obtain ⟨ε,hε,absorb⟩ := absorb_powers hq h1 0 (2*C)
  refine ⟨ε,hε,?_⟩
  filter_upwards [absorb] with N hN
  have bound : (∑ i, (u i)^(N/n) * (v i)^(N%n)) ≤ C * q^N := by
    unfold C
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => padding_bound N hn hq (hu i) (hmax i) (hv i)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (scale_pos ε N).le) ?_
  rw [pow_zero,mul_one] at hN
  linarith only [hN]

end QuantumSpectral
