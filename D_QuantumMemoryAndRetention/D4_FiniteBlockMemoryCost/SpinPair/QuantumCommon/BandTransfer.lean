import QuantumCommon.BandFilter
import QuantumCommon.TargetFilterAngle

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real
variable {p q r a b c s e ℓ μ w γ t u : ℝ} {m : ℕ}

def bandTilt (m : ℕ) (p q c s r a b ℓ e μ w γ : ℝ) : Prop :=
  0 < m ∧ 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ c^2+s^2=1 ∧
    0 < r ∧ r < 1/2 ∧ 0 < a ∧ 0 < b ∧ a*spinSlope p = ℓ ∧ b*spinSlope q = 1 ∧
    (a+b)*spinSlope r = ℓ+1-2*e ∧ 0 < μ ∧ 0 < w ∧ μ*(a+b)*w = γ ∧ bandGate c s ℓ e μ

def bandGain (m : ℕ) (p q r a b e μ t u γ w : ℝ) (j : Fin (m/2+1)) :=
  sourceDualHeight m p q r a b e μ 1 t u * sourceGaussian γ √((m:ℝ)*w) (m*r) j

theorem band_gain (h : bandTilt m p q c s r a b ℓ e μ w γ)
    (j : Fin (m/2+1)) (t u : ℝ) :
    exp ((μ*ℓ)*targetReach p m j t + μ*targetReach q m j u -
      μ*e*(m-2*j.val:ℕ)) ≤ bandGain m p q r a b e μ t u γ w j := by
  obtain ⟨hm,hp,hp',hq,hq',_,hr,hr',ha,hb,hx,hy,hz,hμ,hw,hγ,_⟩ := h
  exact source_dual_reach j hm hp hp' hq hq' hr hr' ha hb hx hy hz hμ hw hγ
    zero_le_one (by rw [one_mul]; apply le_of_eq; congr 1; ring)

variable (h : bandTilt m p q c s r a b ℓ e μ w γ) (j : Fin (m/2+1))
    (x y : spinSpace m → ℂ)
    (hx : (spinSeat m j * (spinSeat m j)ᴴ) *ᵥ x = x)
    (hy : (spinSeat m j * (spinSeat m j)ᴴ) *ᵥ y = y)

include h hx hy

theorem band_gain_below (t u : ℝ) :
    let X := waveBelow 1 (targetEnergy p m) t *ᵥ x
    let Y := waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y
    waveReal X Y ≤ bandGain m p q r a b e μ t u γ w j * (waveNorm X * waveNorm Y) := by
  intro X Y
  have hg := band_gain h j t u
  obtain ⟨_,hp,hp',hq,hq',hu,_,_,ha,_,ha',_,_,hμ,_,_,hf⟩ := h
  have hℓ : 0 < ℓ := ha' ▸ mul_pos ha (spin_slope_pos hp hp')
  exact (target_filter_below (E := μ*e) hu j x y hx hy (spin_slope_pos hp hp')
    (spin_slope_pos hq hq') (mul_pos hμ hℓ).le hμ.le hf t u).trans
    (mul_le_mul_of_nonneg_right hg (mul_nonneg (waveNorm_nonneg _) (waveNorm_nonneg _)))

theorem band_gain_band (z t u : ℝ) :
    let X := waveBand 1 (targetEnergy p m) z t *ᵥ x
    let Y := waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y
    waveReal X Y ≤ bandGain m p q r a b e μ t u γ w j * (waveNorm X * waveNorm Y) := by
  intro X Y
  have hg := band_gain h j t u
  obtain ⟨_,hp,hp',hq,hq',hu,_,_,ha,_,ha',_,_,hμ,_,_,hf⟩ := h
  have hℓ : 0 < ℓ := ha' ▸ mul_pos ha (spin_slope_pos hp hp')
  exact (target_filter_band (E := μ*e) hu j x y hx hy (spin_slope_pos hp hp')
    (spin_slope_pos hq hq') (mul_pos hμ hℓ).le hμ.le hf z t u).trans
    (mul_le_mul_of_nonneg_right hg (mul_nonneg (waveNorm_nonneg _) (waveNorm_nonneg _)))

theorem band_gain_slice (t z u v : ℝ) (l k : ℕ) :
    let X := waveSlice 1 (targetEnergy p m) t z l *ᵥ x
    let Y := waveSlice (spinTurn c s m) (targetEnergy q m) u v k *ᵥ y
    waveReal X Y ≤ bandGain m p q r a b e μ (t+l) (u+k) γ w j * (waveNorm X * waveNorm Y) := by
  intro X Y
  have hg := band_gain h j (t+l) (u+k)
  obtain ⟨_,hp,hp',hq,hq',hu,_,_,ha,_,ha',_,_,hμ,_,_,hf⟩ := h
  have hℓ : 0 < ℓ := ha' ▸ mul_pos ha (spin_slope_pos hp hp')
  exact (target_filter_slice (E := μ*e) hu j x y hx hy (spin_slope_pos hp hp')
    (spin_slope_pos hq hq') (mul_pos hμ hℓ).le hμ.le hf t z u v l k).trans
    (mul_le_mul_of_nonneg_right hg (mul_nonneg (waveNorm_nonneg _) (waveNorm_nonneg _)))

end QuantumCommon
