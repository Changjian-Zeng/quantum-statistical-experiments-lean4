import AngleBridge
import AngleWeighted
import AngleLogTilt

noncomputable section
namespace AngleColumn
open Filter Real AngleContact AngleCenter AngleNormalize
open scoped Topology
set_option maxHeartbeats 1800000

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {c s r t H y : ι → ℝ} {C S R a θ : ℝ}

def column (c s r H y t θ : ℝ) : ℝ → ℝ :=
  AngleTilt.shift c s r (r*exp (-t)) H (X r) y t θ

theorem all_orders (ha : 0 < θ) (hb : θ < π/2)
    (base : Interior C S R) (e : ∀ n, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hr : Tendsto r l (𝓝 R))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ n, 0 < t n)
    (hn : ∀ n, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (hy : ∀ n, y n ∈ Set.Icc (0:ℝ) 1)
    (hu : Tendsto (fun n => AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n)) l (𝓝 a)) :
    ∀ k : ℕ, Tendsto (fun n => iteratedDeriv k
      (column (c n) (s n) (r n) (H n) (y n) (t n) θ) 0) l
      (𝓝 (exp (a-1/3) * iteratedDeriv k AiryEquation.value a)) := by
  have hi : ∀ᶠ n in l, Interior (c n) (s n) (r n) := Eventually.of_forall e
  have hn' : ∀ᶠ n in l, H n*q (c n) (s n) (r n)*t n^3 = 1 := Eventually.of_forall hn
  have hp' : ∀ᶠ n in l, 0 < t n := Eventually.of_forall hp
  obtain ⟨_,o,b,d,f⟩ := AngleShift.limits base hi hc hs hr ht hp' hn' hu
  have hw : Tendsto (fun n => r n * exp (-(t n))) l (𝓝 R) := by
    have h := hr.mul ((Real.continuous_exp.tendsto _).comp ht.neg)
    rw [neg_zero,exp_zero,mul_one] at h
    exact h
  obtain ⟨L,u,v⟩ := AngleTransition.bounded base hc hs hw
  exact AngleWeighted.shift_limit (x := fun n => X (r n)) ha hb hp
    (fun n => AngleBridge.inside (e n) (hp n)) (fun n => size_pos (e n) (hp n) (hn n))
    (fun n => (hy n).1) (fun n => (hy n).2) u v ht f o b d
    (fun n => (e n).radius) (fun _ => rfl)

theorem log_limits (ha : 0 < θ) (hb : θ < π/2)
    (base : Interior C S R) (e : ∀ n, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hr : Tendsto r l (𝓝 R))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ n, 0 < t n)
    (hn : ∀ n, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (hy : ∀ n, y n ∈ Set.Icc (0:ℝ) 1)
    (hu : Tendsto (fun n => AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n)) l (𝓝 a))
    (pos : 0 < AiryEquation.value a) :
    AngleLogTilt.Converges l
      (fun n => column (c n) (s n) (r n) (H n) (y n) (t n) θ) AiryEquation.value a := by
  exact AngleLogTilt.log_limits (l := l) (x := fun n => X (r n))
    (y := y) (H := H) (u := t) (r := r) (W := fun n => r n*exp (-(t n)))
    (Eventually.of_forall fun n => AngleBridge.inside (e n) (hp n))
    (Eventually.of_forall fun n => (e n).radius) (Eventually.of_forall hp)
    (Eventually.of_forall fun _ => rfl) ha.le hb pos
    (all_orders ha hb base e hc hs hr ht hp hn hy hu)

end AngleColumn
