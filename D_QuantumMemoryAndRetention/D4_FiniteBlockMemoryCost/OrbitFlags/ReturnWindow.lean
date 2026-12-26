import ReturnReduction

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {d h : ℕ} {X : Fin h → Space d} {R : ℝ}

theorem stationary_uniform (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (hrows : h ≠ 2 ∨ aux = false) {ρ : Space d} (hρ : IsFaithfulState ρ) (hr : 0 < R)
    (lower : ∀ n m k : ℕ, 0 < m → m ≤ n →
      stationaryComparison k (copies X n) (copies X m) (tensorPowerMat ρ n) →
      (m:ℝ)^(exponent X a) ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*exponent X a) * k) :
    Uniform X aux (exponent X a) := by
  obtain ⟨t,ht,upper⟩ := memory_upper hx a
  let e := exponent X a
  let c := min 1 (4*R)⁻¹
  refine ⟨c, (t:ℝ)^e, by unfold c; positivity, by positivity, fun n m le => ⟨?_, ?_⟩⟩
  · have hf := optimal aux hx le
    have k : 1 ≤ (cost aux X n m : ℝ) := by exact_mod_cast hf.1
    have c1 : c ≤ 1 := min_le_left _ _
    by_cases hm : m = 0
    · subst m
      simp only [Nat.cast_zero,zero_div,max_eq_left zero_le_one,one_pow,mul_one]
      exact c1.trans k
    let b : ℝ := ((n-m:ℕ):ℝ)+1
    by_cases hsmall : (m:ℝ) / b^3 ≤ 1
    · rw [max_eq_left hsmall,one_pow,mul_one]
      exact c1.trans k
    rw [max_eq_right (le_of_not_ge hsmall)]
    have h := lower n m _ (Nat.pos_of_ne_zero hm) le (return_stationary hx hf hrows (tensorPowerMat_isFaithfulState hρ n))
    have bp : 0 < b := by unfold b; positivity
    change c * ((m:ℝ) / b^3)^e ≤ _
    refine (mul_le_mul_of_nonneg_right (min_le_right 1 (4*R)⁻¹) (by positivity)).trans ?_
    rw [div_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact h.trans_eq (by change 4 * R * b^(3*e) * _ = _; ring)
  · exact_mod_cast upper aux n m le

end LieMemory
