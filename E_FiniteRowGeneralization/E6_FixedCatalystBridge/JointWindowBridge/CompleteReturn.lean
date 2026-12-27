import ReturnPair
import UniformPaths
import LieMemorySites
noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {h d n m k : ℕ} {X : Fin h → Space d} {aux : Bool} {R : ℝ}

theorem feasible_stationary (hf : ∀ i, IsFaithfulState (X i))
    (input : Feasible aux X n m k)
    {ρ : Matrix (Word d n) (Word d n) ℂ} (hρ : IsFaithfulState ρ) :
    stationaryComparison k (copies X n) (copies X m) ρ := by
  by_cases hh : h = 2
  · subst h
    have hw (t : ℕ) (i : Fin 2) : IsFaithfulState (copies X t i) :=
      tensorPowerMat_isFaithfulState (hf i) t
    have hp (t : ℕ) (i : Fin 2) := (hw t i).1
    refine stationary_comparison (hp n) (hp m) ?_ hρ
    rcases input.2 with pure | ⟨_,b,A,ha,exactRows⟩
    · exact unaided_comparison pure
    rcases ha.2 with hc | ⟨_,hne⟩
    · exact shared_comparison (hp n) (hp m) ⟨b,A,fun i => (ha.1 i).1,hc,exactRows⟩
    exact pair_comparison (hw n) (hw m) ha.1 (hne 0 1 (by decide)) exactRows
  exact return_stationary hf input (.inl hh) hρ

theorem faithful_uniform (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    {ρ : Space d} (hρ : IsFaithfulState ρ) (hr : 0 < R)
    (tests : 0 < exponent X a → ∀ n m : ℕ, 0 < m → m ≤ n →
      1 < (m:ℝ) / (((n-m:ℕ):ℝ)+1)^3 → WitnessSupply X ρ (exponent X a) R n m) :
    Uniform X aux (exponent X a) := by
  obtain ⟨t,ht,upper⟩ := memory_upper hx a
  let e := exponent X a
  let c := min 1 (4*R)⁻¹
  refine ⟨c, (t:ℝ)^e, by unfold c; positivity, by positivity, fun n m le => ⟨?_, ?_⟩⟩
  · have hf := optimal aux hx le
    have k : 1 ≤ (cost aux X n m : ℝ) := by exact_mod_cast hf.1
    have c1 : c ≤ 1 := min_le_left _ _
    by_cases he : exponent X a = 0
    · rw [he,pow_zero,mul_one]
      exact c1.trans k
    by_cases hm : m = 0
    · subst m
      simp only [Nat.cast_zero,zero_div,max_eq_left zero_le_one,one_pow,mul_one]
      exact c1.trans k
    let b : ℝ := ((n-m:ℕ):ℝ)+1
    by_cases hsmall : (m:ℝ) / b^3 ≤ 1
    · rw [max_eq_left hsmall,one_pow,mul_one]
      exact c1.trans k
    rw [max_eq_right (le_of_not_ge hsmall)]
    have h := supplied_rank (tests (Nat.pos_of_ne_zero he) n m (Nat.pos_of_ne_zero hm) le
      (lt_of_not_ge hsmall)) hρ le (feasible_stationary hx hf (tensorPowerMat_isFaithfulState hρ n))
    have bp : 0 < b := by unfold b; positivity
    change c * ((m:ℝ) / b^3)^e ≤ _
    refine (mul_le_mul_of_nonneg_right (min_le_right 1 (4*R)⁻¹) (by positivity)).trans ?_
    rw [div_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact h.trans_eq (by change 4 * R * b^(3*e) * _ = _; ring)
  · exact_mod_cast upper aux n m le

end LieMemory
