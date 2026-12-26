import QuantumCommon.BinMatrix

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

set_option maxHeartbeats 800000

theorem binSum_step (z : ℝ) (k : ℕ) :
    binSum z (k+1) = binSum z k + z^k := by
  simp [binSum, sum_range_succ]

theorem binSum_power (z : ℝ) (k : ℕ) :
    z^k = 1 + (z-1) * binSum z k := by
  induction k with
  | zero => simp [binSum]
  | succ k ih =>
    rw [binSum_step, pow_succ]
    linear_combination ih

/-- The same affine functional separates both sides, without a branch at one. -/
theorem binLine {z c d : ℝ} (hz : 1/2 ≤ z) (hu : z ≤ 2) (hd : 0 < d)
    (K : ℕ) (F : ℕ → ℝ)
    (he : ∀ k ≤ K, |F k / d - c - binSum z k| ≤ (1/4:ℝ) * z^k) :
    ∃ u v δ : ℝ, 0 < v ∧ 0 < δ ∧
    ∀ k ≤ K, u + v * binSum z k ≤ F k ∧
      F k ≤ (u - δ) + v * binSum z (k+1) := by
  refine ⟨d*(c-1/4), d*((5-z)/4), d*((1/2)^K/4), mul_pos hd (by linarith),
    by positivity, fun k hk => ?_⟩
  have hge := (abs_le.mp (he k hk)).1
  have hle := (abs_le.mp (he k hk)).2
  have hp : (1/2:ℝ)^K ≤ z^k :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans
      (pow_le_pow_left₀ (by norm_num) hz k)
  have hx : 0 ≤ (2-z)*z^k := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  constructor
  · have a : c - 1/4 + ((5-z)/4)*binSum z k ≤ F k / d := by
      linarith only [hge,binSum_power z k]
    linarith only [(le_div_iff₀ hd).mp a]
  · rw [binSum_step]
    have a : F k / d ≤ c - 1/4 - (1/2)^K/4 + ((5-z)/4)*(binSum z k + z^k) := by
      linarith only [hle,hp,hx,binSum_power z k]
    linarith only [(div_le_iff₀ hd).mp a]

variable {I U V : Type} [Fintype U] [Fintype V]

theorem binLine_transfer {A : U → Matrix I I ℂ} {B : V → Matrix I I ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hs : ∑ i, A i = ∑ i, B i) (hp : (∑ i, B i).PosDef)
    {a : U → ℕ} {b : V → ℕ} {K : ℕ}
    (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K) (hi : BinInterval A B a b)
    {z c d : ℝ} (hz : 1/2 ≤ z) (hu : z ≤ 2) (hd : 0 < d)
    (F : ℕ → ℝ)
    (he : ∀ k ≤ K, |F k / d - c - binSum z k| ≤ (1/4:ℝ) * z^k) :
    (binEval A (fun i => F (a i)) - binEval B (fun i => F (b i))).PosDef := by
  obtain ⟨u,v,δ,hv,hδ,hh⟩ := binLine hz hu hd K F he
  exact binEval_transfer hA hB hs hp (hi z hz hu) hv.le hδ
    (fun i => (hh _ (ha i)).1) (fun i => (hh _ (hb i)).2)

end QuantumCommon
