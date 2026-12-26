import QuantumSpectral.WordTags
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A product of finite phase averages extracts any prescribed monomial. -/
noncomputable section
namespace QuantumSpectral
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private def phaseChar (ζ : ℂ) (p k : ι → Fin (n+1)) : ℂ :=
  ∏ i, (ζ ^ (k i).val) ^ (p i).val

private theorem phase_cancel {ζ : ℂ} (hz : IsPrimitiveRoot ζ (n+1))
    (p q : ι → Fin (n+1)) (ne : p ≠ q) :
    ∑ k : ι → Fin (n+1), phaseChar ζ p k / phaseChar ζ q k = 0 := by
  let r (i : ι) := ζ ^ (p i).val / ζ ^ (q i).val
  have eq (k : ι → Fin (n+1)) :
      phaseChar ζ p k / phaseChar ζ q k = ∏ i, r i ^ (k i).val := by
    rw [phaseChar, phaseChar, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold r
    rw [div_pow, pow_right_comm ζ (k i).val (p i).val,
        pow_right_comm ζ (k i).val (q i).val]
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun i (j : Fin (n+1)) => r i ^ j.val)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hne : r i ≠ 1 := by
    intro h
    have e := (div_eq_one_iff_eq (pow_ne_zero (q i).val (hz.ne_zero (Nat.succ_ne_zero n)))).mp h
    exact hi (Fin.ext (hz.pow_inj (p i).isLt (q i).isLt e))
  have pr : r i ^ (n+1) = 1 := by
    unfold r
    rw [div_pow, pow_right_comm ζ (p i).val, pow_right_comm ζ (q i).val,
      hz.pow_eq_one, one_pow, one_pow, div_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => r i ^ j)]
  refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
  rw [mul_geom_sum, pr, sub_self]

theorem phase_bound (c : (ι → Fin (n+1)) → ℂ) (q : ι → Fin (n+1)) (z : ι → ℂ) (b : ℝ)
    (h : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = ‖z i‖) → ‖∑ p, c p * monomialAt n p w‖ ≤ b) :
    ‖c q * monomialAt n q z‖ ≤ b := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(n+1) : ℂ))
  have hz : IsPrimitiveRoot ζ (n+1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)
  have one := hz.norm'_eq_one (Nat.succ_ne_zero n)
  let w (k : ι → Fin (n+1)) (i : ι) := z i * ζ ^ (k i).val
  have wn (k : ι → Fin (n+1)) (i : ι) : ‖w k i‖ = ‖z i‖ := by
    simp [w, norm_pow, one]
  have unit (k : ι → Fin (n+1)) : ‖phaseChar ζ q k‖ = 1 := by
    simp [phaseChar, norm_prod, norm_pow, one]
  let f (k : ι → Fin (n+1)) := (∑ p, c p * monomialAt n p (w k)) / phaseChar ζ q k
  have fe (k : ι → Fin (n+1)) : f k =
      ∑ p, c p * monomialAt n p z * (phaseChar ζ p k / phaseChar ζ q k) := by
    unfold f
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [monomialAt, w, mul_pow, Finset.prod_mul_distrib, phaseChar, mul_div_assoc,
      mul_assoc]
  let N := Fintype.card (ι → Fin (n+1))
  have pos : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have avg : ∑ k, f k = (N : ℂ) * (c q * monomialAt n q z) := by
    simp_rw [fe]
    rw [Finset.sum_comm, Finset.sum_eq_single q]
    · have ne (k : ι → Fin (n+1)) : phaseChar ζ q k ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_eq_of_ne (unit k) one_ne_zero)
      simp only [div_self (ne _), mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    · intro p _ hp
      rw [← Finset.mul_sum, phase_cancel hz p q hp, mul_zero]
    · simp
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    (N : ℝ) * ‖c q * monomialAt n q z‖ = ‖∑ k, f k‖ := by
      rw [avg, norm_mul (N : ℂ), Complex.norm_natCast]
    _ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι → Fin (n+1), b := by
      refine Finset.sum_le_sum fun k _ => ?_
      unfold f
      rw [norm_div, unit, div_one]
      exact h (w k) (wn k)
    _ = (N : ℝ) * b := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QuantumSpectral
