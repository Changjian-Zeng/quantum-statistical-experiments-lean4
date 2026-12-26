import QuantumCommon.BandSupport
import QuantumCommon.TargetFilterEntry
import QuantumCommon.SourcePlane

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

variable {p q r a b c s g e ℓ μ w γ t u : ℝ} {m : ℕ}

def bandGate (c s ℓ e μ : ℝ) : Prop :=
  (targetFilter c s (μ*ℓ) μ)ᴴ * targetFilter c s (μ*ℓ) μ ≤
    (exp (-2*(μ*e)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem band_filter_entry {i l : ℝ} (h : ℕ) (hm : 0 ≤ μ) (hL : 0 ≤ ℓ)
    (hi : 0 ≤ i) (hl : 0 ≤ l) (hf : bandGate c s ℓ e μ) :
    |spinEntry c s h ⌊i⌋₊ ⌊l⌋₊| ≤ exp (μ*(ℓ*i + l-e*h)) := by
  refine (target_filter_entry _ _ _ (E := μ*e) hf).trans (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le hi) (mul_nonneg hm hL),
    mul_le_mul_of_nonneg_left (Nat.floor_le hl) hm]

def bandEntry (c s : ℝ) (h i j : ℕ) := |spinEntry c s h i j|

theorem band_filter_plane (hm : 0 ≤ μ) (hL : 0 ≤ ℓ) (hg : 0 < g)
    (hf : bandGate c s ℓ e μ) :
    sourcePlane (bandEntry c s) m p q g t u ℓ e μ (1+1/(2*g)) := by
  intro j i l hi hl
  exact mul_le_mul_of_nonneg_left (band_filter_entry _ hm hL hi hl hf) (by positivity)

theorem band_real_factor {J : ℝ} {j : Fin (m/2+1)}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hp : 0 < spinSlope p) (hq : 0 < spinSlope q)
    (hg : 0 < g) (hm : bandMargin m p q c s t u g)
    (h : sourceCorner (bandEntry c s) m p q t u g j J) :
    bandFactor m p q c s t u j J := by
  unfold bandFactor
  by_cases he : targetReach p m j t < 0 ∨ targetReach q m j u < 0
  · rw [target_reach_empty j c s hp hq he]
    exact sq_nonneg _
  push Not at he
  obtain ⟨hx,hy,h₁,h₂⟩ := hm j he.1 he.2
  refine (target_floor_mass j hc hs hu hp hq hg hx hy h₁ h₂).trans ?_
  rw [← sq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1+1/(2*g))]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _)) (h he.1 he.2) 2

end QuantumCommon
