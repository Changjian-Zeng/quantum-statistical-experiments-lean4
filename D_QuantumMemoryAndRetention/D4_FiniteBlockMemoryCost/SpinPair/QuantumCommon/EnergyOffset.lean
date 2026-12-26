import QuantumCommon.EnergySize
import QuantumCommon.EnergyShift

/-! Uniform comparison of the exact energy with the binary relative entropy. -/
namespace QuantumCommon
open Real

theorem spin_energy_bounds {p δ : ℝ} {n b : ℕ} (hp : 0 < p) (hq : p < 1/2)
    (hδ : 0 < δ) (hb : 0 < b) (hn : 2*b ≤ n)
    (hl : δ ≤ (b : ℝ)/n) (hr : (b : ℝ)/n ≤ 1/2-δ) :
    -log (spinUpper δ) ≤ spinEnergy p n b - (n : ℝ)*spinDiv ((b : ℝ)/n) p ∧
      spinEnergy p n b - (n : ℝ)*spinDiv ((b : ℝ)/n) p ≤ -log (spinLower δ) := by
  have hn' : 0 < n := by omega
  obtain ⟨h₁,h₂⟩ := spin_size hδ hb hn hl hr
  have hw := spin_weight_pos (hδ.trans_le hl) (by linarith : (b : ℝ)/n < 1/2)
    hn (Nat.zero_le _)
  rw [spin_energy_shift hp hq hn' hn, add_sub_cancel_left]
  have he : spinEnergy ((b : ℝ)/n) n b =
      -log (√(n : ℝ)*spinWeight ((b : ℝ)/n) n b 0) := by
    rw [spinEnergy, Real.log_mul (by positivity) hw.ne']
    ring
  rw [he]
  exact ⟨neg_le_neg (Real.log_le_log ((spin_lower_pos hδ).trans_le h₁) h₂),
    neg_le_neg (Real.log_le_log (spin_lower_pos hδ) h₁)⟩

theorem spin_energy_offset {p δ : ℝ} {n b : ℕ} (hp : 0 < p) (hq : p < 1/2)
    (hδ : 0 < δ) (hb : 0 < b) (hn : 2*b ≤ n)
    (hl : δ ≤ (b : ℝ)/n) (hr : (b : ℝ)/n ≤ 1/2-δ) :
    |spinEnergy p n b - (n : ℝ)*spinDiv ((b : ℝ)/n) p| ≤
      max (log (spinUpper δ)) (-log (spinLower δ)) := by
  obtain ⟨h₁,h₂⟩ := spin_energy_bounds hp hq hδ hb hn hl hr
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans h₁, h₂.trans (le_max_right _ _)⟩

end QuantumCommon
