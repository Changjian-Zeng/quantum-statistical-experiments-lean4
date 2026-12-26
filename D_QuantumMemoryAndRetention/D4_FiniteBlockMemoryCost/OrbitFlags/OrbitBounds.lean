import OrbitSupply

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

/-- Uniform rank bound for a fixed family of positive definite blocks. Their
traces need not equal one. The reference Gibbs density, as well as the
stationary register used inside the argument, has unit trace. -/
theorem block_rank {d h : ℕ} [NeZero d] {X : Fin h → Space d}
    (hf : ∀ i, (X i).PosDef) (a : Fin h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m k : ℕ, 0 < m → m ≤ n →
      faithfulComparison k (copies X n) (copies X m) →
      ((m:ℝ) / (((n-m:ℕ):ℝ)+1)^3)^(exponent X a) ≤ C * k := by
  obtain ⟨F,L,δ,R,legal,_,hg,_,_,hr,_,_,make⟩ := block_mass_prepared_system (X := X) a
  refine ⟨4*R,by positivity,?_⟩
  intro n m k hm le input
  have pos (s : ℕ) (i : Fin h) : (copies X s i).PosDef := tensorPowerMat_posDef (hf i) s
  have steady := stationary_comparison (pos n) (pos m) input (tensorPowerMat_isFaithfulState hg n)
  have sup := block_pulse_supply hf hg legal (centeredLaw (2*exponent X a) δ) n m
  have bound := mass_supplied_rank (make n m hm sup) hg le steady
  rw [div_pow,← pow_mul,div_le_iff₀ (by positivity)]
  exact bound.trans_eq (by ring)

/-- Noncommutation forces a positive integer orbit exponent. -/
theorem block_linear {d : ℕ} [NeZero d] {X : Fin 2 → Space d}
    (hf : ∀ i, (X i).PosDef) (hne : X 0 * X 1 ≠ X 1 * X 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m k : ℕ, 0 < k → m ≤ n →
      faithfulComparison k (copies X n) (copies X m) →
      (m:ℝ) ≤ C * (((n-m:ℕ):ℝ)+1)^3 * k := by
  have he : exponent X 0 ≠ 0 := fun e => hne (((block_exponent_zero_iff hf 0).mp e) 0 1).eq
  obtain ⟨C,hC,bound⟩ := block_rank hf 0
  refine ⟨max 1 C,by positivity,?_⟩
  intro n m k hk le h
  rw [mul_right_comm,← div_le_iff₀ (by positivity)]
  by_cases sm : (m:ℝ) / (((n-m:ℕ):ℝ)+1)^3 ≤ 1
  · exact sm.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by exact_mod_cast hk))
  have hg := lt_of_not_ge sm
  have hm : 0 < m := by
    by_contra! e
    norm_num [Nat.eq_zero_of_le_zero e] at hg
  exact (le_self_pow₀ hg.le he).trans ((bound n m k hm le h).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))

end OrbitFlags

#print axioms OrbitFlags.block_rank
#print axioms OrbitFlags.block_linear
