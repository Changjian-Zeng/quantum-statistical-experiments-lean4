import AngleWeighted
import AngleBridge
import AngleScore

noncomputable section
namespace AngleDirectional
open AngleContact AngleCubic AngleCircle AngleLocal AngleScore AngleCenter
open Filter Real MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 2300000

def coefficient (c s r dh di dj : ℝ) : ℝ :=
  (dh-dj)*alpha c s r - dj*beta c s r - di

theorem coefficient_eq {c s r : ℝ} (e : Interior c s r) (dh di dj : ℝ) :
    coefficient c s r dh di dj =
      -(di + B c s r*dj - (X r+B c s r*Y c s r)*dh) := by
  have k := tangent e 0
  unfold d₁ at k
  rw [← factors e] at k ⊢
  unfold coefficient
  linear_combination dh * k

def baseValue (c s r dh di dj : ℝ) : ℂ :=
  ((dh-dj:ℝ):ℂ)*Complex.log ((c+s*r:ℝ):ℂ) +
    (dj:ℂ)*Complex.log ((s-c*r:ℝ):ℂ) - (di:ℂ)*(log r:ℝ)

def phaseShift (c s r u H x y dh di dj a t : ℝ) : ℂ :=
  let W := r*exp (-u)
  AngleLocal.phase c s W (H+a/u*dh) (H*x+a/u*di) (H*y+a/u*dj) t -
  AngleLocal.phase c s W H (H*x) (H*y) 0 - ((a/u:ℝ):ℂ)*baseValue c s r dh di dj

def curve (c s r u H x y dh di dj θ a : ℝ) : ℝ :=
  (2*π*u)⁻¹ * ∫ t in -θ..θ, (Complex.exp (phaseShift c s r u H x y dh di dj a t)).re

variable {c s r u θ : ℝ}

theorem phase_eq (hr : 0 < r) (hu : 0 < u) (c s H x y dh di dj a t : ℝ) :
    phaseShift c s r u H x y dh di dj a t =
      delta c s (r*exp (-u)) H x y t + (a:ℂ)*score c s r u dh di dj (t/u) := by
  have h : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have ht : u*(t/u)=t := by field_simp
  simp only [phaseShift,delta,score,baseValue,AngleLocal.phase,ht,
    log_mul hr.ne' (exp_pos _).ne',log_exp]
  push_cast
  field_simp
  ring

theorem continuous_score (e : Interior c s r) (hu : 0 < u) (hb : θ < π/2)
    (dh di dj : ℝ) :
    ContinuousOn (fun t => score c s r u dh di dj (t/u)) (Icc (-θ) θ) := by
  let W := r*exp (-u)
  have i : Interior c s W := AngleBridge.inside e hu
  have p : Continuous (leftArg c s W) := by unfold leftArg position; fun_prop
  have q : Continuous (rightArg c s W) := by unfold rightArg position; fun_prop
  have g (t : ℝ) (ht : t ∈ Icc (-θ) θ) :=
    branch i.left i.right i.radius i.inside ((abs_le.mpr ht).trans_lt hb)
  have a := p.continuousOn.clog (fun t ht => (g t ht).1)
  have b := q.continuousOn.clog (fun t ht => (g t ht).2)
  unfold score
  have ht (t : ℝ) : u*(t/u)=t := by field_simp
  simp only [ht]
  unfold W at a b
  fun_prop

theorem derivative (e : Interior c s r) (hu : 0 < u)
    (ha : 0 ≤ θ) (hb : θ < π/2) (H x y dh di dj : ℝ) (k : ℕ) :
    iteratedDeriv k (curve c s r u H x y dh di dj θ) 0 =
      AngleMoment.integral c s (r*exp (-u)) H x y u θ
        (fun v => (score c s r u dh di dj v)^k) := by
  have he : curve c s r u H x y dh di dj θ =
      AngleTilt.tilt (delta c s (r*exp (-u)) H x y)
        (fun t => score c s r u dh di dj (t/u)) u θ := by
    funext a
    unfold curve AngleTilt.tilt
    simp_rw [phase_eq e.radius hu]
  rw [he]
  exact AngleTilt.at_zero ha (AngleTilt.delta_continuous (AngleBridge.inside e hu) hb H x y)
    (continuous_score e hu hb dh di dj) u k

theorem scaled_vertical (b a : ℝ) (k : ℕ) :
    (2*π)⁻¹ * (∫ v : ℝ,
      (((b:ℂ)*(-1+(v:ℂ)*Complex.I))^k * Complex.exp (target a v)).re) =
    b^k * (exp (a-1/3) * iteratedDeriv k AiryEquation.value a) := by
  rw [← AngleWeighted.vertical_eq,← AngleMoment.vertical_identity]
  have e (v : ℝ) :
      (((b:ℂ)*(-1+(v:ℂ)*Complex.I))^k * Complex.exp (target a v)).re =
        b^k * (((-1+(v:ℂ)*Complex.I)^k * Complex.exp (target a v)).re) := by
    rw [mul_pow,← Complex.ofReal_pow,mul_assoc,Complex.re_ofReal_mul]
  simp_rw [e]
  rw [integral_const_mul,mul_left_comm]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {C S R a : ℝ} {c s r t H y : ι → ℝ}

theorem limit (ha : 0 < θ) (hb : θ < π/2)
    (base : Interior C S R) (e : ∀ n, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hr : Tendsto r l (𝓝 R))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ n, 0 < t n)
    (hn : ∀ n, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (hy : ∀ n, y n ∈ Set.Icc (0:ℝ) 1)
    (hu : Tendsto (fun n => AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n)) l (𝓝 a))
    (dh di dj : ℝ) (k : ℕ) :
    Tendsto (fun n => iteratedDeriv k (curve (c n) (s n) (r n) (t n) (H n) (X (r n)) (y n)
      dh di dj θ) 0) l
      (𝓝 ((coefficient C S R dh di dj)^k * (exp (a-1/3) * iteratedDeriv k AiryEquation.value a))) := by
  have hi : ∀ᶠ n in l, Interior (c n) (s n) (r n) := Eventually.of_forall e
  have hn' : ∀ᶠ n in l, H n*q (c n) (s n) (r n)*t n^3 = 1 := Eventually.of_forall hn
  have hp' : ∀ᶠ n in l, 0 < t n := Eventually.of_forall hp
  obtain ⟨_,o,b,d,f⟩ := AngleShift.limits base hi hc hs hr ht hp' hn' hu
  have hw : Tendsto (fun n => r n * exp (-(t n))) l (𝓝 R) := by
    have h := hr.mul ((Real.continuous_exp.tendsto _).comp ht.neg)
    rw [neg_zero,exp_zero,mul_one] at h
    exact h
  obtain ⟨L,u,v⟩ := AngleTransition.bounded base hc hs hw
  obtain ⟨K,hK,hb'⟩ := score_bound base hc hs hr ht hp' hb dh di dj
  let A := fun n v => (score (c n) (s n) (r n) (t n) dh di dj v)^k
  have meas (n : ι) : Measurable (A n) :=
    (score_measurable _ _ _ _ _ _ _).pow_const k
  have hnrm : ∀ᶠ n in l, ∀ v, |t n*v| ≤ θ → ‖A n v‖ ≤ K^k*(1+|v|)^k := by
    filter_upwards [hb'] with n h v m
    unfold A
    rw [norm_pow,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h v m) k
  have lim (v : ℝ) : Tendsto (fun n => A n v) l
      (𝓝 ((((coefficient C S R dh di dj:ℝ):ℂ)*(-1+(v:ℂ)*Complex.I))^k)) := by
    exact (score_limit base hc hs hr ht hp' dh di dj v).pow k
  rw [← scaled_vertical]
  apply (AngleMoment.general_limit (A := A)
    (A₀ := fun v => (((coefficient C S R dh di dj:ℝ):ℂ)*(-1+(v:ℂ)*Complex.I))^k)
    ha hb hp (fun n => AngleBridge.inside (e n) (hp n))
    (fun n => size_pos (e n) (hp n) (hn n)) (fun n => (hy n).1) (fun n => (hy n).2)
    u v ht f o b d meas hnrm lim).congr'
  exact Eventually.of_forall fun n =>
    (derivative (e n) (hp n) ha.le hb (H n) (X (r n)) (y n) dh di dj k).symm


def value (dh di dj : ℝ) (k : ℕ) (p : AngleBridge.Param) : ℝ :=
  (coefficient p.1 p.2.1 p.2.2.1 dh di dj)^k *
    (exp (p.2.2.2-1/3) * iteratedDeriv k AiryEquation.value p.2.2.2)

theorem continuous_value {p : AngleBridge.Param} (e : Interior p.1 p.2.1 p.2.2.1)
    (dh di dj : ℝ) (k : ℕ) : ContinuousAt (value dh di dj k) p := by
  have hm : Continuous (fun x => iteratedDeriv k AiryEquation.value x) := by
    simp_rw [← AngleAffine.moment_eq]
    exact continuous_iff_continuousAt.mpr fun x => (AngleAffine.differentiate k x).continuousAt
  have hd : ContinuousAt (fun z : AngleBridge.Param => iteratedDeriv k AiryEquation.value z.2.2.2) p :=
    (hm.comp continuous_snd.snd.snd).continuousAt
  unfold value coefficient alpha beta
  fun_prop (disch := first | exact e.minus.ne' | exact e.plus.ne')

theorem uniform (ha : 0 < θ) (hb : θ < π/2)
    {K : Set AngleBridge.Param} (hk : IsCompact K)
    (hK : ∀ p ∈ K, Interior p.1 p.2.1 p.2.2.1) (dh di dj : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ c s r H y t : ℝ, 0 < t → t < τ → y ∈ Icc (0:ℝ) 1 →
      H*q c s r*t^3 = 1 → (c,s,r,AngleShift.arg c s r y H t) ∈ K →
      |iteratedDeriv k (curve c s r t H (X r) y dh di dj θ) 0 -
        value dh di dj k (c,s,r,AngleShift.arg c s r y H t)| < ε := by
  by_contra! h
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose c s r H y t pos small bounded eq mem bad using fun n => h (u n) (hu n)
  let p := fun n => (c n,s n,r n,AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n))
  obtain ⟨v,hv,φ,hφ,hp⟩ := hk.tendsto_subseq (x := p) mem
  have ht : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n => (pos n).le) (fun n => (small n).le) h0
  have w := limit (y := fun n => y (φ n)) (H := fun n => H (φ n)) ha hb (hK v hv)
    (fun n => hK (p (φ n)) (mem (φ n))) hp.fst_nhds hp.snd_nhds.fst_nhds
    hp.snd_nhds.snd_nhds.fst_nhds (ht.comp hφ.tendsto_atTop) (fun n => pos (φ n))
    (fun n => eq (φ n)) (fun n => bounded (φ n)) hp.snd_nhds.snd_nhds.snd_nhds dh di dj k
  have z := (w.sub ((continuous_value (hK v hv) dh di dj k).tendsto.comp hp)).abs
  unfold value at z
  rw [sub_self,abs_zero] at z
  obtain ⟨n,hn⟩ := (z.eventually_lt_const hε).exists
  exact (bad (φ n)).not_gt hn

end AngleDirectional
