import UseExchange

/-! Mixing every row with the same uniform average preserves the average,
the entire set of realizing channels, and makes all supports equal. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype τ] {X : τ → Sq I} {Y : τ → Sq J}

def arcRootAverage (X : τ → Sq I) : Sq I := (Fintype.card τ : ℂ)⁻¹ • ∑ i, X i

def arcRootMix (X : τ → Sq I) (i : τ) : Sq I := (2:ℂ)⁻¹ • (arcRootAverage X + X i)

theorem arcRootMix_sum (X : τ → Sq I) : ∑ i, arcRootMix X i = ∑ i, X i := by
  rcases isEmpty_or_nonempty τ with h|h
  · simp
  have hn : (Fintype.card τ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [arcRootMix,arcRootAverage,← Finset.smul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn]
  rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem arcRootMix_average (X : τ → Sq I) :
    arcRootAverage (arcRootMix X) = arcRootAverage X := by
  rw [arcRootAverage,arcRootMix_sum]
  rfl

theorem arcRootAverage_linear (T : Sq I →ₗ[ℂ] Sq J) (h : ∀ i, T (X i) = Y i) :
    T (arcRootAverage X) = arcRootAverage Y := by
  simp only [arcRootAverage,map_smul,map_sum,h]

theorem arcRootMix_linear (T : Sq I →ₗ[ℂ] Sq J) :
    (∀ i, T (arcRootMix X i) = arcRootMix Y i) ↔ ∀ i, T (X i) = Y i := by
  constructor
  · intro h i
    have e := arcRootAverage_linear T h
    rw [arcRootMix_average,arcRootMix_average] at e
    have f := congrArg (fun M : Sq J => (2:ℂ) • M) (h i)
    simp only [arcRootMix,map_smul,map_add,e,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at f
    exact add_left_cancel f
  intro h i
  rw [arcRootMix,arcRootMix,map_smul,map_add,arcRootAverage_linear T h,h]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem arcRootMix_exact (X : τ → Sq I) (Y : τ → Sq J) :
    Exact (arcRootMix X) (arcRootMix Y) ↔ Exact X Y := by
  constructor
  · rintro ⟨T,h⟩
    exact ⟨T,(arcRootMix_linear T.toLinearMap).mp h⟩
  rintro ⟨T,h⟩
  exact ⟨T,(arcRootMix_linear T.toLinearMap).mpr h⟩

omit [DecidableEq I] in
theorem arcRootAverage_quantum [Nonempty τ] (hx : ∀ i, IsQuantumState (X i)) :
    IsQuantumState (arcRootAverage X) := by
  have hn : (Fintype.card τ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hp : 0 ≤ (Fintype.card τ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact_mod_cast (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card τ) : (0:ℝ) ≤ _))
  refine ⟨(Matrix.posSemidef_sum _ fun i _ => (hx i).1).smul hp,?_⟩
  simp only [arcRootAverage,trace_smul,trace_sum,(hx _).2,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul,inv_mul_cancel₀ hn]

omit [DecidableEq I] in
theorem arcRootMix_quantum (hx : ∀ i, IsQuantumState (X i)) (i : τ) :
    IsQuantumState (arcRootMix X i) := by
  let _ : Nonempty τ := ⟨i⟩
  have ha := arcRootAverage_quantum hx
  refine ⟨(ha.1.add (hx i).1).smul (show 0 ≤ (2:ℂ)⁻¹ by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_inv]
    exact_mod_cast (by norm_num : (0:ℝ) ≤ 2⁻¹)),?_⟩
  rw [arcRootMix,trace_smul,trace_add,ha.2,(hx i).2,smul_eq_mul]
  norm_num

omit [DecidableEq I] in
theorem arcRootMix_supported (hx : ∀ i, IsQuantumState (X i)) (i j : τ) :
    supportedIn (arcRootMix X i) (arcRootMix X j) := by
  classical
  let _ : Nonempty τ := ⟨i⟩
  apply domain_trans (B := ∑ k, X k)
  · apply domain_of_le
    rw [← arcRootMix_sum,← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact Matrix.posSemidef_sum _ fun k _ => (arcRootMix_quantum hx k).1
  have hp : 0 < (2:ℝ)⁻¹ * (Fintype.card τ : ℝ)⁻¹ := by positivity
  apply domain_of_scaled hp
  rw [arcRootMix,arcRootAverage,smul_add,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_natCast,← smul_smul,
    add_sub_cancel_left]
  exact (hx j).1.smul (show 0 ≤ (2:ℂ)⁻¹ by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_inv]
    exact_mod_cast (by norm_num : (0:ℝ) ≤ 2⁻¹))

end QuantumCommon
