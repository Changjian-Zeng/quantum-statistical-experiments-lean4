import QuantumCommon.EnergyChoice
import QuantumCommon.EnergyOffset

/-! Passing from an interior interval in relative entropy coordinates to actual spectral levels. -/
noncomputable section
namespace QuantumCommon
open Real

def sourceOffset (δ : ℝ) := max (log (spinUpper δ)) (-log (spinLower δ))

def sourceBase (p : ℝ) (n b : ℕ) := (n:ℝ)*spinDiv ((b:ℝ)/n) p

variable {n : ℕ} {p δ w l z K t : ℝ}

theorem source_energy_offset (b : Fin (n/2+1)) (hp : 0 < p) (hq : p < 1/2)
    (hn : 0 < n) (hδ : 0 < δ)
    (hl : δ ≤ (b.val:ℝ)/n) (hr : (b.val:ℝ)/n ≤ 1/2-δ) :
    |spinEnergy p n b.val - sourceBase p n b.val| ≤ sourceOffset δ := by
  have hb : 0 < b.val := by
    have h := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hl
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < δ*n) h)
  exact spin_energy_offset hp hq hδ hb (by omega) hl hr

theorem source_energy_fits {I : Type} (u : I → Fin (n/2+1))
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hδ : 0 < δ) (hw : 0 ≤ w)
    (hI : ∀ i, δ ≤ ((u i).val:ℝ)/n ∧ ((u i).val:ℝ)/n ≤ 1/2-δ)
    (hL : ∀ i, sourceBase p n (u i).val + sourceOffset δ + spinSlope p*w ≤ l)
    (hU : ∀ i, z ≤ sourceBase p n (u i).val - sourceOffset δ +
      spinSlope p*((n-2*(u i).val:ℕ):ℝ)) :
    energyFits (fun i => n-2*(u i).val) (fun i => spinEnergy p n (u i).val)
      (spinSlope p) w l z := by
  have hs := spin_slope_pos hp hq
  have h i := abs_le.mp (source_energy_offset (u i) hp hq hn hδ (hI i).1 (hI i).2)
  constructor
  · intro i
    linarith only [(h i).2, hL i, mul_le_mul_of_nonneg_left (Nat.floor_le hw) hs.le]
  · intro i
    linarith only [(h i).1, hU i, hs]

theorem source_energy_zone {I : Type} (u : I → Fin (n/2+1))
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hδ : 0 < δ)
    (i : I) (j : Fin (n-2*(u i).val+1))
    (hl : δ ≤ ((u i).val:ℝ)/n) (hr : ((u i).val:ℝ)/n ≤ 1/2-δ)
    (hz : energyZone (fun i => n-2*(u i).val) (fun i => spinEnergy p n (u i).val)
      (spinSlope p) w K t i j) :
    sourceBase p n (u i).val + spinSlope p*j.val ∈
      Set.Icc (t-K*w-sourceOffset δ) (t+sourceOffset δ) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (source_energy_offset (u i) hp hq hn hδ hl hr)
  obtain ⟨h₃,h₄⟩ := hz
  exact ⟨by linarith only [h₂,h₃], by linarith only [h₁,h₄]⟩

end QuantumCommon
