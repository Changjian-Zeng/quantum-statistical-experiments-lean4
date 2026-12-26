import SaddleField

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact
open ArcDifferential (Path Coord D)
set_option maxHeartbeats 2000000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ L : ℝ}

structure Contact (l : Filter ι) (p : ι → Data) (C S R θ L : ℝ) : Prop where
  interior : Interior C S R
  hc : Tendsto (fun n => (p n).c) l (𝓝 C)
  hs : Tendsto (fun n => (p n).s) l (𝓝 S)
  hr : Tendsto (fun n => (p n).R) l (𝓝 R)
  hy : Tendsto (fun n => (p n).y) l (𝓝 (Y C S R))
  shape : Regime l p L (-2*q C S R) θ

theorem Contact.small (g : Contact l p C S R θ L) : θ < π/2 :=
  g.shape.small.trans_lt (by linarith [pi_pos])

theorem Contact.loss (g : Contact l p C S R θ L) :
    Tendsto (fun n => (p n).t/(p n).mass) l (𝓝 0) := by
  simp_rw [Data.scale_eq]
  have f := (g.hs.mul g.hr).div (g.hc.add (g.hs.mul g.hr)) g.interior.plus.ne'
  have k := (g.hc.mul g.hr).div (g.hs.sub (g.hc.mul g.hr)) g.interior.minus.ne'
  rw [← contact_flat g.interior]
  exact ((g.hy.const_sub 1).mul (f.mul (f.const_sub 1))).sub
    (g.hy.mul (k.mul (k.const_add 1)))

theorem Contact.coeff (g : Contact l p C S R θ L) (d : Path l) :
    Tendsto (fun n => (p n).coeff (d.vec n)) l (𝓝 (d.limit C S R)) := by
  have f := (g.hs.mul g.hr).div (g.hc.add (g.hs.mul g.hr)) g.interior.plus.ne'
  have k := (g.hc.mul g.hr).div (g.hs.sub (g.hc.mul g.hr)) g.interior.minus.ne'
  exact ((((d.tends.fst_nhds.sub d.tends.snd_nhds.snd_nhds).mul f).sub
    (d.tends.snd_nhds.snd_nhds.mul k)).sub d.tends.snd_nhds.fst_nhds)

def pathList (m : List (Path l)) (n : ι) := m.map (fun d => d.vec n)

theorem Contact.product (g : Contact l p C S R θ L) (m : List (Path l)) :
    Tendsto (fun n => (p n).product (pathList m n)) l
      (𝓝 ((m.map (fun d => d.limit C S R)).prod)) := by
  induction m with
  | nil => exact tendsto_const_nhds
  | cons d m ih => exact (g.coeff d).mul ih

theorem volume_limit (m : List (Path l)) (L : ℝ) :
    Tendsto (fun n => volumeFactor L (pathList m n)) l
      (𝓝 (volumeFactor L (m.map Path.dest))) := by
  induction m with
  | nil => exact tendsto_const_nhds
  | cons d m ih =>
    have w : Continuous (width L) := by unfold width; fun_prop
    exact (w.continuousAt.tendsto.comp d.tends).mul ih

theorem weight_limit (m : List (Path l)) (L : ℝ) :
    Tendsto (fun n => weightLoss L (pathList m n)) l
      (𝓝 (weightLoss L (m.map Path.dest))) := by
  have h (n : ι) : (pathList m n).length = m.length := List.length_map _
  simp only [weightLoss,h,List.length_map]
  exact (((volume_limit m L).mul_const _).mul_const _).mul_const _

def Close (l : Filter ι) (p : ι → Data) (f g : ι → ℂ) : Prop :=
  Tendsto (fun n => (f n-g n)/((p n).mass:ℂ)) l (𝓝 0)

theorem Contact.negligible (g : Contact l p C S R θ L) (m : List (Path l)) :
    Close l p (fun n => (p n).mixed θ (pathList m n))
      (fun n => ((p n).product (pathList m n):ℂ) * (p n).moment θ m.length) := by
  have h := g.loss.mul (weight_limit m L)
  rw [zero_mul] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [g.shape.shape] with n hn
  have e := hn.integral_bound g.shape.ratio g.small (pathList m n)
  rw [show (pathList m n).length = m.length from List.length_map _] at e
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p n).mass_pos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right e (p n).mass_pos.le

variable [l.IsCountablyGenerated]

theorem Contact.quot_close (g : Contact l p C S R θ L) (m : List (Path l)) :
    Close l p (fun n => ((p n).quot θ (pathList m n):ℂ))
      (fun n => ((p n).product (pathList m n):ℂ) * (p n).ratio θ m.length) := by
  have h := (show Tendsto _ l _ from g.negligible m).div (g.shape.moment 0) gaussian_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with n
  simp only [Pi.div_apply,Data.quot_eq _ g.shape.cut g.small,Data.ratio]
  ring

theorem Contact.quot_limit (g : Contact l p C S R θ L) (m : List (Path l)) :
    Tendsto (fun n => ((p n).quot θ (pathList m n):ℂ)) l
      (𝓝 ((((m.map (fun d => d.limit C S R)).prod:ℝ):ℂ) *
        (gaussian m.length 0/gaussian 0 0))) := by
  have w := (g.product m).ofReal.mul (g.shape.moment_ratio m.length)
  have k := ((show Tendsto _ l _ from g.quot_close m).mul g.shape.scale.ofReal).add w
  rw [zero_mul,zero_add] at k
  apply k.congr'
  filter_upwards with n
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (p n).mass_pos.ne'),sub_add_cancel]

theorem Contact.nonzero (g : Contact l p C S R θ L) :
    ∀ᶠ n in l, ArcDifferential.field (p n).base (p n).line (p n).t θ [] 0 ≠ 0 := by
  filter_upwards [(g.shape.moment 0).eventually_ne gaussian_zero] with n hn
  rw [← Data.empty,Data.mixed_eq _ g.shape.cut g.small] at hn
  exact fun h => hn (by rw [h,mul_zero,Complex.ofReal_zero])

end SaddleResponse

