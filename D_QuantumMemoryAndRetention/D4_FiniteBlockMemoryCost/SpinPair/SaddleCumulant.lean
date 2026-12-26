import SaddleNormal

noncomputable section
namespace SaddleResponse
open Real Filter Topology
set_option maxHeartbeats 1400000

def Data.ratio (p : Data) (θ : ℝ) (k : ℕ) := p.moment θ k / p.moment θ 0

def Data.second (p : Data) (θ : ℝ) := p.ratio θ 2 - p.ratio θ 1 ^ 2
def Data.thirdLog (p : Data) (θ : ℝ) :=
  p.ratio θ 3 - 3*p.ratio θ 1*p.ratio θ 2 + 2*p.ratio θ 1 ^ 3

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {p : ι → Data} {L b θ : ℝ}

theorem Regime.moment (g : Regime l p L b θ) (k : ℕ) :
    Tendsto (fun n => (p n).moment θ k) l (𝓝 (gaussian k 0)) := by
  have f := ((g.first_correction k).mul g.scale.ofReal).add
    (((gaussian_continuous k).tendsto _).comp g.drift)
  rw [Complex.ofReal_zero,mul_zero,zero_add] at f
  apply f.congr'
  filter_upwards with n
  rw [Function.comp_apply,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (p n).mass_pos.ne'),
    sub_add_cancel]

theorem Regime.moment_ratio (g : Regime l p L b θ) (k : ℕ) :
    Tendsto (fun n => (p n).ratio θ k) l (𝓝 (gaussian k 0 / gaussian 0 0)) :=
  (g.moment k).div (g.moment 0) gaussian_zero

theorem Regime.ratio_diff (g : Regime l p L b θ) (k : ℕ) :
    Tendsto (fun n => ((p n).ratio θ k - gaussian k (p n).drift / gaussian 0 (p n).drift) /
      ((p n).mass:ℂ)) l (𝓝 (((b:ℂ)/6 * gaussian (k+3) 0) / gaussian 0 0)) := by
  have h := g.first_correction 0
  norm_num [gaussian_three] at h
  have v := ((gaussian_continuous k).tendsto _).comp g.drift
  have w := ((gaussian_continuous 0).tendsto _).comp g.drift
  have a := ((g.first_correction k).div (g.moment 0) gaussian_zero).sub
    (((v.div w gaussian_zero).mul h).div (g.moment 0) gaussian_zero)
  rw [mul_zero,zero_div,sub_zero] at a
  apply a.congr'
  filter_upwards [(g.moment 0).eventually_ne gaussian_zero,w.eventually_ne gaussian_zero] with n h₁ h₂
  simp only [Function.comp_apply,Pi.div_apply,Data.ratio] at h₂ ⊢
  have h₃ := Complex.ofReal_ne_zero.mpr (p n).mass_pos.ne'
  field_simp
  ring

theorem Regime.leading (g : Regime l p L b θ) :
    Tendsto (fun n => (p n).ratio θ 1) l (𝓝 0) ∧
    Tendsto (fun n => (p n).ratio θ 2) l (𝓝 (-1)) ∧
    Tendsto (fun n => (p n).second θ) l (𝓝 (-1)) := by
  have a := g.moment_ratio 1
  have b := g.moment_ratio 2
  simp only [gaussian_one,Complex.ofReal_zero,neg_zero,zero_mul,zero_div] at a
  norm_num [gaussian_two,gaussian_zero,neg_div] at b
  exact ⟨a,b,by simpa [Data.second] using b.sub (a.pow 2)⟩

theorem Regime.skew (g : Regime l p L b θ) :
    Tendsto (fun n => (p n).thirdLog θ / ((p n).mass:ℂ)) l (𝓝 (-(b:ℂ))) := by
  have a := g.ratio_diff 1
  have c := g.ratio_diff 2
  have d := g.ratio_diff 3
  have w := ((gaussian_continuous 0).tendsto _).comp g.drift
  have u := g.drift.ofReal
  rw [Complex.ofReal_zero] at u
  obtain ⟨h₁,h₂,_⟩ := g.leading
  have r := (d.sub ((a.mul h₂).add (u.neg.mul c) |>.const_mul 3)).add
    ((a.mul (((h₁.pow 2).add (h₁.mul u.neg)).add (u.neg.pow 2))).const_mul 2)
  convert! r.congr' (f₂ := fun n => (p n).thirdLog θ / ((p n).mass:ℂ)) ?_ using 2
  · norm_num [gaussian_six,gaussian_five,gaussian_four]
    have hz := gaussian_zero
    field_simp
    ring
  filter_upwards [w.eventually_ne gaussian_zero] with n hn
  simp only [Function.comp_apply] at hn
  have h₃ := Complex.ofReal_ne_zero.mpr (p n).mass_pos.ne'
  simp only [gaussian_one,gaussian_two,gaussian_three,mul_div_cancel_right₀ _ hn,
    Data.thirdLog]
  field_simp
  ring

theorem Regime.strict (g : Regime l p L b θ) (hb : b < 0) :
    ∀ᶠ n in l, ((p n).second θ).re < -1/2 ∧
      -b/2 * (p n).mass < ((p n).thirdLog θ).re := by
  have m := Complex.continuous_re.continuousAt.tendsto.comp g.leading.2.2
  have r := Complex.continuous_re.continuousAt.tendsto.comp g.skew
  simp only [Complex.neg_re,Complex.one_re,Complex.ofReal_re] at m r
  filter_upwards [m.eventually_lt_const (show -(1:ℝ)< -1/2 by norm_num),
    r.eventually_const_lt (show -b/2 < -b by linarith)] with n hn hx
  refine ⟨hn,?_⟩
  simp only [Function.comp_apply,Complex.div_ofReal_re] at hx
  exact (lt_div_iff₀ (p n).mass_pos).mp hx

end SaddleResponse

