import TiltRegular

noncomputable section
namespace AngleLogTilt
open Real Filter Topology Set AngleTilt AngleContact AiryEquation

variable {ι : Type*} {l : Filter ι} {c s r W H x y u : ι → ℝ} {a θ : ℝ}

theorem log_limits (he : ∀ᶠ n in l, Interior (c n) (s n) (W n))
    (hr : ∀ᶠ n in l, 0 < r n) (hu : ∀ᶠ n in l, 0 < u n)
    (hw : ∀ᶠ n in l, W n = r n*exp (-(u n))) (ha : 0 ≤ θ) (hb : θ < π/2)
    (hp : 0 < value a)
    (h : ∀ k : ℕ, Tendsto (fun n =>
      iteratedDeriv k (shift (c n) (s n) (r n) (W n) (H n) (x n) (y n) (u n) θ) 0)
      l (𝓝 (exp (a-1/3)*iteratedDeriv k value a))) :
    Converges l (fun n => shift (c n) (s n) (r n) (W n) (H n) (x n) (y n) (u n) θ) value a := by
  apply quotient_limits _ airy_regular (exp_pos _) hp h
  filter_upwards [he,hr,hu,hw] with n e f g w
  exact shift_regular e f g w ha hb _ _ _

def Signs (F : ℝ → ℝ) (d : ℝ) : Prop :=
  0 < F 0 ∧ deriv (fun v => log (F v)) 0 < -d ∧
  deriv (deriv (fun v => log (F v))) 0 < -d ∧
  d < deriv (deriv (deriv (fun v => log (F v)))) 0

theorem log_interval :
    ∃ ρ > 0, ∀ M : ℝ, 0 ≤ M → ∃ d > 0, ∀ a ∈ Icc (-ρ) M,
    ∀ {ι : Type*} {l : Filter ι} {c s r W H x y u : ι → ℝ} {θ : ℝ},
    (∀ᶠ n in l, Interior (c n) (s n) (W n)) →
    (∀ᶠ n in l, 0 < r n) → (∀ᶠ n in l, 0 < u n) →
    (∀ᶠ n in l, W n = r n*exp (-(u n))) → 0 ≤ θ → θ < π/2 →
    (∀ k : ℕ, Tendsto (fun n =>
      iteratedDeriv k (shift (c n) (s n) (r n) (W n) (H n) (x n) (y n) (u n) θ) 0)
      l (𝓝 (exp (a-1/3)*iteratedDeriv k value a))) →
    ∀ᶠ n in l, Signs (shift (c n) (s n) (r n) (W n) (H n) (x n) (y n) (u n) θ) d := by
  obtain ⟨ρ,hρ,f⟩ := AiryWindow.log_interval AiryEquation.solution
  refine ⟨ρ,hρ,fun M hm => ?_⟩
  obtain ⟨d,hd,g⟩ := f M hm
  refine ⟨d/2,half_pos hd,fun a ha => ?_⟩
  intro ι l c s r W H x y u θ he hr hu hw hθ hθ' h
  obtain ⟨p,t,v,w⟩ := g a ha
  obtain ⟨b,m,n⟩ := log_limits he hr hu hw hθ hθ' (hd.trans_le p) h
  have z := neg_lt_neg (half_lt_self hd)
  have j := (base_limit h).eventually_const_lt (mul_pos (exp_pos _) (hd.trans_le p))
  exact j.and ((b.eventually_lt_const (t.trans_lt z)).and
    ((m.eventually_lt_const (v.trans_lt z)).and
      (n.eventually_const_lt ((half_lt_self hd).trans_le w))))

end AngleLogTilt