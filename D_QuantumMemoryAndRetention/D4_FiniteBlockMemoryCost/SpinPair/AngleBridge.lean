import AngleReal
import AngleNormalize
import AngleTransition

noncomputable section
namespace AngleBridge
open Filter Real AngleContact AngleCenter AngleNormalize AngleEntropy AngleLocal
open scoped Topology
set_option maxHeartbeats 1800000

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {c s r t H y : ι → ℝ} {C S R a θ : ℝ}

def ratio (c s r H y t θ : ℝ) : ℝ :=
  model c s (r*exp (-t)) H (H*X r) (H*y) θ / (amplitude H (X r) y * t)

theorem inside {c s r t : ℝ} (h : Interior c s r) (ht : 0 < t) :
    Interior c s (r*exp (-t)) := by
  refine ⟨h.left,h.right,h.unit,mul_pos h.radius (exp_pos _),?_⟩
  exact (mul_lt_mul_of_pos_left
    (mul_lt_of_lt_one_right h.radius (AngleTurning.shift_lt ht)) h.left).trans h.inside

theorem model_limit (ha : 0 < θ) (hb : θ < π/2)
    (base : Interior C S R) (e : ∀ n, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hr : Tendsto r l (𝓝 R))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ n, 0 < t n)
    (hn : ∀ n, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (hy : ∀ n, y n ∈ Set.Icc (0:ℝ) 1)
    (hu : Tendsto (fun n => AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n)) l (𝓝 a)) :
    Tendsto (fun n => ratio (c n) (s n) (r n) (H n) (y n) (t n) θ) l
      (𝓝 (AiryEquation.value a)) := by
  have hi : ∀ᶠ n in l, Interior (c n) (s n) (r n) := Eventually.of_forall e
  have hn' : ∀ᶠ n in l, H n*q (c n) (s n) (r n)*t n^3 = 1 := Eventually.of_forall hn
  have hp' : ∀ᶠ n in l, 0 < t n := Eventually.of_forall hp
  obtain ⟨_,o,b,d,f⟩ := AngleShift.limits base hi hc hs hr ht hp' hn' hu
  have hw : Tendsto (fun n => r n * exp (-(t n))) l (𝓝 R) := by
    have h := hr.mul ((Real.continuous_exp.tendsto _).comp ht.neg)
    rw [neg_zero,exp_zero,mul_one] at h
    exact h
  obtain ⟨L,u,v⟩ := AngleTransition.bounded base hc hs hw
  exact cancel_limit base hi hc hs hr ht hp' hn' hu (AngleReal.arc_limit ha hb hp
    (fun n => inside (e n) (hp n)) (fun n => size_pos (e n) (hp n) (hn n))
    (fun n => (hy n).1) (fun n => (hy n).2) u v ht f o b d)


abbrev Param := ℝ × ℝ × ℝ × ℝ

theorem uniform (ha : 0 < θ) (hb : θ < π/2)
    {K : Set Param} (hk : IsCompact K)
    (hK : ∀ p ∈ K, Interior p.1 p.2.1 p.2.2.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ c s r H y t : ℝ, 0 < t → t < τ → y ∈ Set.Icc (0:ℝ) 1 →
      H*q c s r*t^3 = 1 → (c,s,r,AngleShift.arg c s r y H t) ∈ K →
      |ratio c s r H y t θ - AiryEquation.value (AngleShift.arg c s r y H t)| < ε := by
  by_contra! h
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose c s r H y t pos small bounded eq mem bad using fun n => h (u n) (hu n)
  let p := fun n => (c n,s n,r n,AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n))
  obtain ⟨v,hv,φ,hφ,hp⟩ := hk.tendsto_subseq (x := p) mem
  have ht : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n => (pos n).le) (fun n => (small n).le) h0
  have w := model_limit (y := fun n => y (φ n)) (H := fun n => H (φ n)) ha hb (hK v hv) (fun n => hK (p (φ n)) (mem (φ n)))
    hp.fst_nhds hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds.fst_nhds (ht.comp hφ.tendsto_atTop)
    (fun n => pos (φ n)) (fun n => eq (φ n)) (fun n => bounded (φ n)) hp.snd_nhds.snd_nhds.snd_nhds
  have z := (w.sub ((AiryEquation.ode.1 v.2.2.2).continuousAt.tendsto.comp
    hp.snd_nhds.snd_nhds.snd_nhds)).abs
  rw [sub_self,abs_zero] at z
  obtain ⟨n,hn⟩ := (z.eventually_lt_const hε).exists
  exact (bad (φ n)).not_gt hn

end AngleBridge
