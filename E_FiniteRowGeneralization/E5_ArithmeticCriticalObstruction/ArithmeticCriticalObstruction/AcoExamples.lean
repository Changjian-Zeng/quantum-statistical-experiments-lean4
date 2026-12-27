import AcoConsequences

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker


theorem rational_instance {p q : ℕ} (hq : 2 ≤ q) (hc : p.Coprime q)
    (ht : (p:ℝ) / q ∈ Set.Icc (1/3:ℝ) (2/3)) :
    let u := sliceBase q
    let v := stepBase q ^ p
    CriticalData u v ∧ IsLeast {d | CatalyticDim (src u v) (tgt u v) d} q ∧
      (∀ n, 0 < n → (plainBlocks (src u v) (tgt u v) n n ↔ residue p q n)) ∧
      (∀ n, 0 < n → plainBlocks (src u v) (tgt u v) n n → 2*q-2 ≤ n) ∧
      ∀ n, 4*q ≤ n → plainBlocks (src u v) (tgt u v) n n := by
  have hu : 1 < sliceBase q := lt_trans (by norm_num) (slice_bounds_two hq).1
  have hv : 0 < stepBase q ^ p := pow_pos (zero_lt_one.trans (step_gt_two hq)) _
  have hm := (slice_log p hq).symm
  have hh := ht
  rw [hm] at hh
  have hvu : stepBase q ^ p ≤ sliceBase q := by
    exact pow_le_pow_right₀ (step_gt_two hq).le (fraction_bounds ht (by omega : 0 < q)
      (rfl : (p:ℝ)/q = _)).2.1.le
  have g : stepBase q ^ p ∈ Set.Icc (1:ℝ) 3 :=
    ⟨one_le_pow₀ (step_gt_two hq).le, hvu.trans (slice_bounds_two hq).2.le⟩
  have h₀ : 0 < q := by omega
  have a := zero_lt_one.trans hu
  exact ⟨⟨site_card,fun d r => ⟨experiment_faithful a hv d r,
    experiment_floor ⟨hu.le,(slice_bounds_two hq).2.le⟩ g d r, slice_entries p hq d r⟩,
    row_conflict a hv,rate_one hu hv hh⟩,catalytic_least hu hv hh h₀ hc hm,
    fun _ hn => block_iff_residue hu hv hh (slice_irrat hq) h₀ hc hm hn,
    fun _ hn => block_lower hu hv hh (slice_irrat hq) h₀ hc hm hn,
    fun _ hn => block_large hu hv hh h₀ hm hn⟩

theorem four_eleven (n : ℕ) (hn : 0 < n) :
    let u := sliceBase 11
    let v := stepBase 11 ^ 4
    IsLeast {d | CatalyticDim (src u v) (tgt u v) d} 11 ∧
      (plainBlocks (src u v) (tgt u v) n n ↔ (27 ≤ n ∧ n ≤ 30) ∨ 34 ≤ n) := by
  have h := rational_instance (p := 4) (q := 11) (by decide) (by decide)
    (by norm_num [Set.mem_Icc])
  refine ⟨h.2.1,(h.2.2.1 n hn).trans ?_⟩
  unfold residue
  omega

end ArithmeticCriticalObstruction

