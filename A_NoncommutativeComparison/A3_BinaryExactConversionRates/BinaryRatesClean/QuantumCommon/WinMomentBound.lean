import QuantumCommon.WinMoment

/-! Prescribed dyadic width and spectral bounds for powers. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem winMoment_shift_le {c : ℝ} {p t : ℕ} (hp : (2:ℝ)^p < 16*c) (hc : c ≤ 2^t) :
    p ≤ t+3 := by
  have h : (2:ℝ)^p < 2^(t+4) := by
    rw [pow_add]
    linarith
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h)

theorem winMoment_block_le {x : ℝ} {L n N : ℕ} (hx : x⁻¹ ≤ ((2:ℝ)^L)^n)
    (h : L*n ≤ N) : x⁻¹ ≤ (2:ℝ)^N := by
  rw [← pow_mul] at hx
  exact hx.trans (pow_le_pow_right₀ (by norm_num) h)

variable {U V I : Type} [Fintype U] [Fintype V] [Fintype I] [DecidableEq I]
    {P : U → Sq I} {Q : V → Sq I} {x : U → ℝ} {y : V → ℝ} {c : ℝ}

/-- The shift may be fixed in advance for several comparisons at once. -/
theorem winMoment_fixed (p N : ℕ) (hp : ∀ i, (P i).PosSemidef) (hq : ∀ j, (Q j).PosSemidef)
    (ht : ∑ i, P i = ∑ j, Q j) (hx : ∀ i, 0 < x i ∧ x i ≤ 1)
    (hy : ∀ j, 0 < y j ∧ y j ≤ 1) (hc : 1 ≤ c) (hm : WinMoment P Q x y c)
    (hX : ∀ i, (x i)⁻¹ ≤ 2^N) (hY : ∀ j, (y j)⁻¹ ≤ 2^N) (hs : 8*c ≤ 2^p) :
    ∃ (a : U → ℕ) (b : V → ℕ), (∀ i, a i ≤ p+N) ∧ (∀ j, b j ≤ p+N) ∧
      (∀ i, 2^a i * ((2:ℝ)^p)⁻¹ ≤ (x i)⁻¹) ∧
      (∀ j, ((2:ℝ)^p*y j)⁻¹ ≤ 2^b j * ((2:ℝ)^p)⁻¹) ∧ BinInterval P Q a b := by
  choose a ha ha' using fun i => winMoment_floor p (hx i)
  choose b hb hb' using fun j => winMoment_ceil hc hs (hy j)
  refine ⟨a,b,?_,?_,ha,hb,?_⟩
  · intro i
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add, mul_comm]
    have h := (ha i).trans (hX i)
    rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  · intro j
    have h₁ : c⁻¹ * (y j)⁻¹ ≤ 2^N :=
      (mul_le_of_le_one_left (inv_nonneg.mpr (hy j).1.le) (inv_le_one_of_one_le₀ hc)).trans (hY j)
    have h₂ : (2:ℝ)^p / 2 * (c⁻¹*(y j)⁻¹) ≤ 2^p * 2^N :=
      mul_le_mul (half_le_self (by positivity)) h₁
        (mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (hy j).1.le)) (by positivity)
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ _)).trans ((hb' j).trans h₂)
  · exact winInterval_close fun _ hl hu hz =>
      winMoment_nonzero hp hq ht (fun i => (hx i).1) (fun j => (hy j).1)
        (lt_of_lt_of_le zero_lt_one hc) hm (by positivity) ha' hb' hl hu hz

theorem winMoment_bound (N : ℕ) (hp : ∀ i, (P i).PosSemidef) (hq : ∀ j, (Q j).PosSemidef)
    (ht : ∑ i, P i = ∑ j, Q j) (hx : ∀ i, 0 < x i ∧ x i ≤ 1)
    (hy : ∀ j, 0 < y j ∧ y j ≤ 1) (hc : 1 ≤ c) (hm : WinMoment P Q x y c)
    (hX : ∀ i, (x i)⁻¹ ≤ 2^N) (hY : ∀ j, (y j)⁻¹ ≤ 2^N) :
    ∃ (p : ℕ) (a : U → ℕ) (b : V → ℕ), 8*c ≤ 2^p ∧ (2:ℝ)^p < 16*c ∧
      (∀ i, a i ≤ p+N) ∧ (∀ j, b j ≤ p+N) ∧
      (∀ i, 2^a i * ((2:ℝ)^p)⁻¹ ≤ (x i)⁻¹) ∧
      (∀ j, ((2:ℝ)^p*y j)⁻¹ ≤ 2^b j * ((2:ℝ)^p)⁻¹) ∧ BinInterval P Q a b := by
  obtain ⟨p,hl,hu⟩ := winMoment_shift hc
  obtain ⟨a,b,h⟩ := winMoment_fixed p N hp hq ht hx hy hc hm hX hY hl
  exact ⟨p,a,b,hl,hu,h⟩

end QuantumCommon
