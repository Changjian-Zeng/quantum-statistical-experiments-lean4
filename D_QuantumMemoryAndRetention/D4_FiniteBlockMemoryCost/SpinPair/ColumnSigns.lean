import ColumnLimit

noncomputable section
namespace AngleColumn
open Filter Real AngleContact AngleCenter AngleNormalize
open scoped Topology
set_option maxHeartbeats 1800000

theorem narrow {F : ℝ → ℝ} {d b : ℝ} (h : AngleLogTilt.Signs F d) (le : b ≤ d) :
    AngleLogTilt.Signs F b :=
  ⟨h.1,h.2.1.trans_le (neg_le_neg le),h.2.2.1.trans_le (neg_le_neg le),
    le.trans_lt h.2.2.2⟩

theorem signs :
    ∃ ρ > 0, ∀ M : ℝ, 0 ≤ M → ∃ d > 0, ∀ a ∈ Set.Icc (-ρ) M,
    ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
      {c s r t H y : ι → ℝ} {C S R θ : ℝ},
    0 < θ → θ < π/2 → Interior C S R → (∀ n, Interior (c n) (s n) (r n)) →
    Tendsto c l (𝓝 C) → Tendsto s l (𝓝 S) → Tendsto r l (𝓝 R) →
    Tendsto t l (𝓝 0) → (∀ n, 0 < t n) →
    (∀ n, H n*q (c n) (s n) (r n)*t n^3 = 1) →
    (∀ n, y n ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (fun n => AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n)) l (𝓝 a) →
    AngleLogTilt.Converges l
      (fun n => column (c n) (s n) (r n) (H n) (y n) (t n) θ) AiryEquation.value a ∧
    ∀ᶠ n in l, d < column (c n) (s n) (r n) (H n) (y n) (t n) θ 0 ∧
      AngleLogTilt.Signs (column (c n) (s n) (r n) (H n) (y n) (t n) θ) d := by
  obtain ⟨ρ,hρ,f⟩ := AngleLogTilt.log_interval
  obtain ⟨σ,hσ,g⟩ := AiryWindow.log_interval AiryEquation.solution
  refine ⟨min ρ σ,lt_min hρ hσ,fun M hm => ?_⟩
  obtain ⟨d,hd,j⟩ := f M hm
  obtain ⟨b,hb,w⟩ := g M hm
  have pos := mul_pos (exp_pos (-σ-1/3)) hb
  refine ⟨min d (exp (-σ-1/3)*b/2),lt_min hd (half_pos pos),fun a h => ?_⟩
  intro ι l _ c s r t H y C S R θ ha small base e hc hs hr ht hp hn hy hu
  have h₁ : -ρ ≤ a := (neg_le_neg (min_le_left ρ σ)).trans h.1
  have h₂ : -σ ≤ a := (neg_le_neg (min_le_right ρ σ)).trans h.1
  have v := (w a ⟨h₂,h.2⟩).1
  have jets := all_orders ha small base e hc hs hr ht hp hn hy hu
  have lower : exp (-σ-1/3)*b ≤ exp (a-1/3)*AiryEquation.value a :=
    mul_le_mul (Real.exp_le_exp.mpr (sub_le_sub_right h₂ _)) v hb.le (exp_pos _).le
  have t₀ := (AngleLogTilt.base_limit jets).eventually_const_lt
    ((half_lt_self pos).trans_le lower)
  have t₁ := j a ⟨h₁,h.2⟩ (l := l) (x := fun n => X (r n))
    (y := y) (H := H) (u := t) (r := r) (W := fun n => r n*exp (-(t n)))
    (Eventually.of_forall fun n => AngleBridge.inside (e n) (hp n))
    (Eventually.of_forall fun n => (e n).radius) (Eventually.of_forall hp)
    (Eventually.of_forall fun _ => rfl) ha.le small jets
  refine ⟨log_limits ha small base e hc hs hr ht hp hn hy hu (hb.trans_le v),?_⟩
  filter_upwards [t₀,t₁] with n h₀ h₃
  exact ⟨(min_le_right _ _).trans_lt h₀,narrow h₃ (min_le_left _ _)⟩

end AngleColumn
