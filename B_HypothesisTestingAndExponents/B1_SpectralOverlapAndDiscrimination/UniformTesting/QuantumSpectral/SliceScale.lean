import QuantumSpectral.SliceUpper
import QuantumSpectral.SliceShiftPSD

/-! Normalize an arbitrary positive comparison radius by a common logarithmic shift. -/
noncomputable section
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder

private theorem log_scale_inv {c : ℝ} (hc : 0 < c) (n : ℕ) :
    scale (-(2*Real.log c)) n = (c^(2*n))⁻¹ := by
  rw [scale,mul_neg,Real.exp_neg,Real.exp_nat_mul,two_mul,Real.exp_add,
    Real.exp_log hc,pow_mul,pow_two]

private theorem exists_rescale {c : ℝ} (hc : 0 < c) {P Q : ℝ → Prop}
    (e : ∀ x : ℝ, P (x*c) ↔ Q x) :
    (∃ q : ℝ, 0 < q ∧ q < c ∧ P q) ↔ (∃ q : ℝ, 0 < q ∧ q < 1 ∧ Q q) := by
  constructor
  · rintro ⟨q,hq,lt,h⟩
    refine ⟨q/c,div_pos hq hc,(div_lt_one hc).mpr lt,(e _).mp ?_⟩
    rwa [div_mul_cancel₀ _ hc.ne']
  · rintro ⟨q,hq,lt,h⟩
    exact ⟨q*c,mul_pos hq hc,mul_lt_of_lt_one_left hc lt,(e q).mpr h⟩

variable {m : ℕ} {S R : Set (Space m)}
  (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
  (d r : ℝ) {c : ℝ} (hc : 0 < c)
include ks kr ns nr hs hr hc

theorem scale_power_psd (w q : ℝ) (n : ℕ) :
    blockLoss S R d r n ≤ w*(q*c)^(2*n) ↔
      blockLoss S R (d + -(2*Real.log c)) (r + -(2*Real.log c)) n ≤ w*q^(2*n) := by
  rw [shift_block_loss_psd ks kr ns nr hs hr d r (-(2*Real.log c)) n,
    log_scale_inv hc,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_pow,mul_assoc]

theorem scale_frequent_psd :
    (∃ q : ℝ, 0 < q ∧ q < c ∧ ∃ᶠ n in atTop, blockLoss S R d r n ≤ q^(2*n)) ↔
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ᶠ n in atTop,
      blockLoss S R (d + -(2*Real.log c)) (r + -(2*Real.log c)) n ≤ q^(2*n)) := by
  apply exists_rescale hc
  intro q
  have e (n : ℕ) : blockLoss S R d r n ≤ (q*c)^(2*n) ↔
      blockLoss S R (d + -(2*Real.log c)) (r + -(2*Real.log c)) n ≤ q^(2*n) := by
    simpa only [one_mul] using scale_power_psd ks kr ns nr hs hr d r hc 1 q n
  exact ⟨fun h => h.mono fun n hn => (e n).mp hn, fun h => h.mono fun n hn => (e n).mpr hn⟩

theorem scale_lossBound_at_psd (q : ℝ) :
    LossBound S R d r (q*c) ↔
      LossBound S R (d + -(2*Real.log c)) (r + -(2*Real.log c)) q := by
  unfold LossBound
  simp only [scale_power_psd ks kr ns nr hs hr d r hc]

theorem scale_lossBound_psd :
    (∃ q : ℝ, 0 < q ∧ q < c ∧ LossBound S R d r q) ↔
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ LossBound S R (d + -(2*Real.log c)) (r + -(2*Real.log c)) q) :=
  exists_rescale hc (scale_lossBound_at_psd ks kr ns nr hs hr d r hc)

end QuantumSpectral

#print axioms QuantumSpectral.scale_power_psd
#print axioms QuantumSpectral.scale_frequent_psd
#print axioms QuantumSpectral.scale_lossBound_at_psd
#print axioms QuantumSpectral.scale_lossBound_psd
