import QuantumCommon.BinPadding

/-! A shared dyadic lower bound absorbs the full Choi environment dimension. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1100000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {A : Sq I} {B : Sq G}

theorem binPower_floor (_ha : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hs : (A - (t:ℂ) • 1).PosSemidef) (n : ℕ) :
    (tensorPowerMat A n - ((t^n:ℝ):ℂ) • 1).PosSemidef := by
  have he : tensorPowerMat ((t:ℂ) • (1 : Sq I)) n =
      ((t^n:ℝ):ℂ) • (1 : Sq (Fin n → I)) := by
    rw [← tensorPowerMat_one]
    ext x y : 1
    simp only [tensorPowerMat_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]
  rw [← he]
  exact indexOrder_tensor_mono
    (PosSemidef.one.smul (show (0:ℂ) ≤ (t:ℂ) by exact_mod_cast ht)) hs n

theorem binPower_scalar {a b i g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : 0 ≤ i) (hg : 0 ≤ g) :
    ∃ L : ℕ, ∀ n m : ℕ, let t := ((2:ℝ)^(L*(n+m)))⁻¹
      t ≤ a^n ∧ t * (i^n * g^m) ≤ b^m := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (max (1/a) (max i (g/b)))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨ha',h⟩ := max_lt_iff.mp hL
  obtain ⟨hi',hg'⟩ := max_lt_iff.mp h
  let s := ((2:ℝ)^L)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have h₁ : s ≤ a := by
    rw [show s = 1 / (2:ℝ)^L by simp [s], div_le_iff₀ (by positivity), mul_comm]
    exact ((div_lt_iff₀ ha).mp ha').le
  have h₂ : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h₃ : s*i ≤ 1 := by
    rw [show s = 1 / (2:ℝ)^L by simp [s], one_div_mul_eq_div, div_le_iff₀ (by positivity),
      one_mul]
    exact hi'.le
  have h₄ : s*g ≤ b := by
    rw [show s = 1 / (2:ℝ)^L by simp [s], one_div_mul_eq_div, div_le_iff₀ (by positivity),
      mul_comm]
    exact ((div_lt_iff₀ hb).mp hg').le
  refine ⟨L,fun n m => ?_⟩
  dsimp only
  rw [pow_mul,← inv_pow,pow_add]
  change s^n * s^m ≤ a^n ∧ s^n * s^m * (i^n * g^m) ≤ b^m
  constructor
  · exact (mul_le_of_le_one_right (pow_nonneg hs.le n) (pow_le_one₀ hs.le h₂)).trans
      (pow_le_pow_left₀ hs.le h₁ n)
  · rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (mul_nonneg hs.le hi) h₃)).trans
      (pow_le_pow_left₀ (mul_nonneg hs.le hg) h₄ m)

theorem binPower_common (ha : A.PosDef) (hb : B.PosDef) :
    ∃ L : ℕ, ∀ n m : ℕ, let t := ((2:ℝ)^(L*(n+m)))⁻¹
      (tensorPowerMat A n - (t:ℂ) • 1).PosSemidef ∧
      (tensorPowerMat B m -
        ((t * Fintype.card ((Fin n → I) × (Fin m → G)) : ℝ):ℂ) • 1).PosSemidef := by
  obtain ⟨a,ha',ha₀⟩ := mean_psd_scale ha PosSemidef.one
  obtain ⟨b,hb',hb₀⟩ := mean_psd_scale hb PosSemidef.one
  obtain ⟨L,hL⟩ := binPower_scalar ha' hb' (Nat.cast_nonneg (Fintype.card I))
    (Nat.cast_nonneg (Fintype.card G))
  refine ⟨L,fun n m => ?_⟩
  obtain ⟨h₁,h₂⟩ := hL n m
  refine ⟨binPadding_reduce PosSemidef.one h₁ (binPower_floor ha.posSemidef ha'.le ha₀ n),
    binPadding_reduce PosSemidef.one ?_ (binPower_floor hb.posSemidef hb'.le hb₀ m)⟩
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    using h₂

end QuantumCommon
