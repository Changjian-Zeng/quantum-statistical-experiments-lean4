import BiSequence
noncomputable section
namespace SpectralPairs
open Filter Topology

def face (T S G t r q z : ℂ) :=
  let h := (1+q)^2
  q*(T*S-t*r*G)^2 + h*(t*r*T*S*G-r*T^3*G-t*S^3-3*t^2*r^2*G^2) +
  h^2*(z*T*S*G+3*q*z^2*G^2)-h^3*z^2*G^2

def tip (T S G t r q : ℂ) :=
  let h := (1+q)^2
  t*r*(T*S-t*r*G)^2 + h*(t*r*T*S*G-r*T^3*G-t*S^3-3*t^2*r^2*G^2) +
  h^2*(T*S*G+3*t*r*G^2)-h^3*G^2

def upper (T S G t r q z a b c d : ℂ) :=
  let h := (1+q)^2
  c*(T*S-t*r*G)^2 + h*(a*r*T*S*G-b*T^3*G-a*S^3-3*a*t*r^2*G^2) +
  h^2*(d*T*S*G+3*q*d*z*G^2)-h^3*d*z*G^2

theorem face_eq (T S G t r q z : ℂ) (m : ℂ) (hm : m ≠ 0) :
    face T S G t r q z = m * upper T S G t r q z (t/m) (r/m) (q/m) (z/m) := by
  unfold face upper
  dsimp only
  field_simp

theorem line_first (a b c t r : ℂ) :
    lineGap a b c t r t = t^4 *
      face (firstForm a b c t r) (nextForm a b c t r) (lastForm a b c) t r t r := by
  unfold lineGap discr face
  ring

theorem line_last (a b c t r : ℂ) :
    lineGap a b c t r r = t^2*r^2 *
      face (firstForm a b c t r) (nextForm a b c t r) (lastForm a b c) t r r t := by
  unfold lineGap discr face
  ring

theorem line_outer (a b c t r : ℂ) :
    lineGap a b c t r (t*r) = t^4*r^2 *
      tip (firstForm a b c t r) (nextForm a b c t r) (lastForm a b c) t r (t*r) := by
  unfold lineGap discr tip
  ring

theorem limit_power {v : ℝ} (h : 0 < v) (l : v < 1) :
    Tendsto (fun j : ℕ => (v : ℂ)^j) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.le l)

set_option maxHeartbeats 1200000 in
theorem leading {a b c : ℂ} {t r : ℝ}
    (ht : 0 < t) (lt : t < 1) (hr : 0 < r) (lr : r < 1)
    {p q : ℂ} {m : ℕ → ℂ} (mn : ∀ i, m i ≠ 0)
    (pt : Tendsto (fun i => (t:ℂ)^i / m i) atTop (𝓝 p))
    (pr : Tendsto (fun i => (r:ℂ)^i / m i) atTop (𝓝 q))
    (e : ZeroLine a b c t r t) :
    (a^2-(a+b-1))*(p*(a+b-1)^2 - q*a*lastForm a b c) = 0 := by
  let W (s : ℂ × ℂ × ℂ × ℂ) := upper (firstForm a b c s.1 s.2.1)
    (nextForm a b c s.1 s.2.1) (lastForm a b c)
    s.1 s.2.1 s.1 s.2.1 s.2.2.1 s.2.2.2 s.2.2.1 s.2.2.2
  have cont : Continuous W := by
    have ht : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.1) := continuous_fst
    have hr : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.2.1) := continuous_fst.comp continuous_snd
    have hp : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.2.2.1) :=
      (continuous_fst.comp continuous_snd).comp continuous_snd
    have hq : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.2.2.2) :=
      (continuous_snd.comp continuous_snd).comp continuous_snd
    have hT := ((continuous_const (y := a)).add (ht.const_mul b)).add ((ht.const_mul c).mul hr)
    have hS := ((continuous_const (y := a+b-1)).add (hr.const_mul (a+c-1))).add
      ((ht.const_mul (b+c-1)).mul hr)
    have hG : Continuous (fun _ : ℂ × ℂ × ℂ × ℂ => lastForm a b c) := continuous_const
    have hh := (ht.const_add 1).pow 2
    have v := hp.mul (((hT.mul hS).sub ((ht.mul hr).mul hG)).pow 2)
    have y := ((((hp.mul hr).mul hT).mul hS).mul hG)
    have z := ((y.sub ((hq.mul (hT.pow 3)).mul hG)).sub (hp.mul (hS.pow 3))).sub
      ((((hp.const_mul 3).mul ht).mul (hr.pow 2)).mul (hG.pow 2))
    have l := (((hq.mul hT).mul hS).mul hG).add
      ((((ht.const_mul 3).mul hq).mul hr).mul (hG.pow 2))
    exact ((v.add (hh.mul z)).add ((hh.pow 2).mul l)).sub
      ((((hh.pow 3).mul hq).mul hr).mul (hG.pow 2))
  have L := (cont.tendsto _).comp ((limit_power ht lt).prodMk_nhds
    ((limit_power hr lr).prodMk_nhds (pt.prodMk_nhds pr)))
  have z : W (0,0,p,q) = 0 := by
    apply tendsto_nhds_unique L
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    have t0 := pow_ne_zero i (Complex.ofReal_ne_zero.mpr ht.ne')
    have h := e i
    rw [line_first, face_eq _ _ _ _ _ _ _ _ (mn i)] at h
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ t0))).resolve_left
      (mn i)).symm
  simp only [W, upper, firstForm, nextForm] at z
  linear_combination z

set_option maxHeartbeats 1200000 in
theorem trailing {a b c : ℂ} {t r : ℝ}
    (ht : 0 < t) (lt : t < 1) (hr : 0 < r) (lr : r < 1)
    {p q : ℂ} {m : ℕ → ℂ} (mn : ∀ i, m i ≠ 0)
    (pt : Tendsto (fun i => (t:ℂ)^i / m i) atTop (𝓝 p))
    (pr : Tendsto (fun i => (r:ℂ)^i / m i) atTop (𝓝 q))
    (e : ZeroLine a b c t r r) :
    ((a+b-1)^2-a*lastForm a b c)*(q*a^2-p*(a+b-1)) = 0 := by
  let W (s : ℂ × ℂ × ℂ × ℂ) := upper (firstForm a b c s.1 s.2.1)
    (nextForm a b c s.1 s.2.1) (lastForm a b c)
    s.1 s.2.1 s.2.1 s.1 s.2.2.1 s.2.2.2 s.2.2.2 s.2.2.1
  have cont : Continuous W := by
    have ht : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.1) := continuous_fst
    have hr : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.2.1) := continuous_fst.comp continuous_snd
    have hp : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.2.2.1) :=
      (continuous_fst.comp continuous_snd).comp continuous_snd
    have hq : Continuous (fun s : ℂ × ℂ × ℂ × ℂ => s.2.2.2) :=
      (continuous_snd.comp continuous_snd).comp continuous_snd
    have hT := ((continuous_const (y := a)).add (ht.const_mul b)).add ((ht.const_mul c).mul hr)
    have hS := ((continuous_const (y := a+b-1)).add (hr.const_mul (a+c-1))).add
      ((ht.const_mul (b+c-1)).mul hr)
    have hG : Continuous (fun _ : ℂ × ℂ × ℂ × ℂ => lastForm a b c) := continuous_const
    have hh := (hr.const_add 1).pow 2
    have v := hq.mul (((hT.mul hS).sub ((ht.mul hr).mul hG)).pow 2)
    have y := ((((hp.mul hr).mul hT).mul hS).mul hG)
    have z := ((y.sub ((hq.mul (hT.pow 3)).mul hG)).sub (hp.mul (hS.pow 3))).sub
      ((((hp.const_mul 3).mul ht).mul (hr.pow 2)).mul (hG.pow 2))
    have l := (((hp.mul hT).mul hS).mul hG).add
      ((((hr.const_mul 3).mul hp).mul ht).mul (hG.pow 2))
    exact ((v.add (hh.mul z)).add ((hh.pow 2).mul l)).sub
      ((((hh.pow 3).mul hp).mul ht).mul (hG.pow 2))
  have L := (cont.tendsto _).comp ((limit_power ht lt).prodMk_nhds
    ((limit_power hr lr).prodMk_nhds (pt.prodMk_nhds pr)))
  have z : W (0,0,p,q) = 0 := by
    apply tendsto_nhds_unique L
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    have t0 := pow_ne_zero i (Complex.ofReal_ne_zero.mpr ht.ne')
    have h := e i
    rw [line_last, face_eq _ _ _ _ _ _ _ _ (mn i)] at h
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ t0) (pow_ne_zero _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')))))).resolve_left
      (mn i)).symm
  simp only [W, upper, firstForm, nextForm] at z
  linear_combination z

end SpectralPairs

