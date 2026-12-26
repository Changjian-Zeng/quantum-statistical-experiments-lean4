import QuantumCommon.GapSparse

/-! Uniform bounds for finite exponential sums averaged over rotations. -/
namespace QuantumCommon

/-- A large exceptional set makes the left side nonpositive. On small sets
the same frequency block is long enough for elimination. -/
theorem gap_sparse_mass {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (ζ w : I → ℂ) {M : ℕ} {σ η μ : ℝ}
    (hm : 0 < M) (hz : ∀ i, ‖ζ i‖ = 1) (hs : 0 ≤ σ)
    (hη : ∑ i ∈ Sᶜ, ‖w i‖ ≤ η) (hμ : 0 ≤ μ)
    (h0 : μ ≤ ‖sparseSum Finset.univ ζ w 0‖ + σ)
    (hf : ∀ r : ℕ, M ≤ r → r < 3*M → ‖sparseSum Finset.univ ζ w r‖ ≤ σ) :
    (1 - 2 * (S.card : ℝ) / ((4*M : ℕ) : ℝ)) * μ ≤ (2 : ℝ)^(6*M+1) * (σ + η) := by
  have heta : 0 ≤ η := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hη
  have hq : (0 : ℝ) < ((4*M : ℕ) : ℝ) := by positivity
  by_cases h : S.card ≤ 2*M
  · have hle := gap_sparse_full S ζ w M hz hs hη (fun r hr ht => hf r hr (by omega))
    have hA : (4 : ℝ)^(M + S.card) ≤ (2 : ℝ)^(6*M) := by
      rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hB : (1 : ℝ) ≤ 2^(6*M) := one_le_pow₀ (by norm_num)
    have hsum : 0 ≤ σ + η := add_nonneg hs heta
    calc
      _ ≤ μ := mul_le_of_le_one_left hμ (sub_le_self _ (by positivity))
      _ ≤ (4 : ℝ)^(M + S.card) * (σ + η) + η + σ :=
        h0.trans (add_le_add hle le_rfl)
      _ ≤ (2 : ℝ)^(6*M) * (σ + η) + 2^(6*M) * (σ + η) := by
        rw [add_assoc, add_comm η]
        exact add_le_add (mul_le_mul_of_nonneg_right hA hsum)
          (le_mul_of_one_le_left hsum hB)
      _ = _ := by rw [pow_succ]; ring
  · have hcard : ((4*M : ℕ) : ℝ) ≤ 2 * (S.card : ℝ) := by
      exact_mod_cast (show 4*M ≤ 2*S.card by omega)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((one_le_div hq).mpr hcard))
      hμ).trans (by positivity)

/-- A count and a residual bound averaged over the same rotations suffice.
No individual rotation is chosen. -/
theorem gap_rotation_sum {U q : ℕ} (d : Fin U → ℕ) (β : Fin U → ℝ)
    {m σ η A : ℝ} (hu : 0 < U) (hq : 0 < q) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hd : ∑ b, (d b : ℝ) ≤ (U : ℝ) * q / 4)
    (hβ : ∑ b, β b ≤ (U : ℝ) * η)
    (hall : ∀ b, (1 - 2 * (d b : ℝ) / (q : ℝ)) * m ≤ A * (σ + β b)) :
    m / 2 ≤ A * (σ + η) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hu' : (0 : ℝ) < U := by exact_mod_cast hu
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hall b)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  have hl : (U : ℝ)/2 ≤ U - 2 * (∑ b, (d b : ℝ)) / q := by
    have ht : 2 * (∑ b, (d b : ℝ)) / q ≤ (U : ℝ)/2 :=
      (div_le_iff₀ hq').mpr (by linarith)
    linarith
  apply le_of_mul_le_mul_left _ hu'
  calc
    _ = (U : ℝ)/2 * m := by ring
    _ ≤ A * ((U : ℝ) * σ + ∑ b, β b) :=
      (mul_le_mul_of_nonneg_right hl hm).trans hh
    _ ≤ A * ((U : ℝ) * σ + U * η) :=
      mul_le_mul_of_nonneg_left (by linarith) hA
    _ = _ := by ring

end QuantumCommon
