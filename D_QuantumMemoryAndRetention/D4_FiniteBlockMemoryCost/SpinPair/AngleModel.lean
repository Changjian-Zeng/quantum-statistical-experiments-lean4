import AngleArc
import BinomialRatio
noncomputable section
namespace AngleModel
open AngleCircle AngleArc Real
set_option maxHeartbeats 1000000
variable {c s r a d N ε : ℝ} {h i j : ℕ}

def model (c s r : ℝ) (h i j : ℕ) (a : ℝ) :=
  exp (BinomialRatio.logModel h i j) / r^i * arc c s r h i j a

theorem relative_log {u v : ℝ} (hv : 0 < v) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (hu : |u - v| ≤ ε*v) : 0 < u ∧ |log u - log v| ≤ 2*ε := by
  obtain ⟨l,b⟩ := abs_le.mp hu
  have h : v/2 ≤ u := by nlinarith
  have p : 0 < u := by linarith
  have e := log_le_sub_one_of_pos (div_pos p hv)
  have f := log_le_sub_one_of_pos (div_pos hv p)
  rw [log_div p.ne' hv.ne'] at e
  rw [log_div hv.ne' p.ne'] at f
  have r1 : u/v ≤ 2*ε+1 := (div_le_iff₀ hv).mpr (by nlinarith)
  have r2 : v/u ≤ 2*ε+1 := (div_le_iff₀ p).mpr (by nlinarith)
  exact ⟨p,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem entry_estimate (hr : 0 < r) (u : 0 < c+s*r) (v : 0 < s-c*r)
    (ha : 0 ≤ a) (hp : a ≤ π) (hD : 0 ≤ curve c s r h j)
    (hd : 0 < d) (hn : 0 < N) (li : d*N ≤ (i:ℝ)) (hi : d*N ≤ (h:ℝ)-i)
    (lj : d*N ≤ (j:ℝ)) (hj : d*N ≤ (h:ℝ)-j)
    (he : 0 ≤ ε) (hs : ε ≤ 1/2) (hpos : 0 < arc c s r h i j a)
    (hb : center c s r h j * exp (-(curve c s r h j * loss a)) ≤ ε * arc c s r h i j a) :
    0 < entry c s h i j ∧ 0 < model c s r h i j a ∧
    |log (entry c s h i j) - log (model c s r h i j a)| ≤ (1/(8*d^3))/N^3 + 2*ε := by
  obtain ⟨hf,ef⟩ := relative_log hpos he hs ((arc_tail u v ha hp hD i).trans hb)
  obtain ⟨hw,ew⟩ := BinomialRatio.norm_scaled hd hn li hi lj hj
  change 0 < AngleCircle.normFactor h i j at hw
  change |log (AngleCircle.normFactor h i j) - _| ≤ _ at ew
  rw [full_entry c s hr, model]
  have hpow := pow_pos hr i
  refine ⟨mul_pos (div_pos hw hpow) hf, mul_pos (div_pos (exp_pos _) hpow) hpos, ?_⟩
  rw [log_mul (div_pos hw hpow).ne' hf.ne', log_mul (div_pos (exp_pos _) hpow).ne' hpos.ne',
    log_div hw.ne' hpow.ne', log_div (exp_pos _).ne' hpow.ne', log_exp]
  obtain ⟨f,g⟩ := abs_le.mp ef
  obtain ⟨l,m⟩ := abs_le.mp ew
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end AngleModel

