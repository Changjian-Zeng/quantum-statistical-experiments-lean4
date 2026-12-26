import ScoreAssembly

noncomputable section
namespace AngleScore
open Real Filter Topology AngleContact

variable {ι : Type*} {l : Filter ι} {c s r u : ι → ℝ} {C S R θ : ℝ}

theorem score_limit (h : Interior C S R) (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S))
    (hr : Tendsto r l (𝓝 R)) (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < u n)
    (dh di dj v : ℝ) :
    Tendsto (fun n => score (c n) (s n) (r n) (u n) dh di dj v) l
      (𝓝 (((((dh-dj)*alpha C S R-dj*beta C S R-di):ℝ):ℂ) * (-1+(v:ℂ)*Complex.I))) := by
  have a := (quotient_limit (left_min h) hc (hs.mul hr) hu hp v).const_mul ((dh-dj:ℝ):ℂ)
  have b := (quotient_limit (right_min h) hs (hc.mul hr).neg hu hp v).const_mul (dj:ℂ)
  have e := (a.add b).sub_const ((di:ℂ)*Z v)
  have m : ((dh-dj:ℝ):ℂ) * (((S*R/(C+S*R):ℝ):ℂ)*Z v) +
      (dj:ℂ)*(((-(C*R)/(S+ -(C*R)):ℝ):ℂ)*Z v) - (di:ℂ)*Z v =
      ((((dh-dj)*alpha C S R-dj*beta C S R-di):ℝ):ℂ) * (-1+(v:ℂ)*Complex.I) := by
    rw [alpha,beta,Z,← sub_eq_add_neg,neg_div]
    push_cast
    ring
  rw [m] at e
  exact e.congr' (Eventually.of_forall fun n => (score_eq (c n) (s n) (r n) (u n) dh di dj v).symm)

theorem score_estimate {c s r u v A B : ℝ}
    (a : ‖quotient c (s*r) u v‖ ≤ A*(1+|v|))
    (b : ‖quotient s (-(c*r)) u v‖ ≤ B*(1+|v|)) (dh di dj : ℝ) :
    ‖score c s r u dh di dj v‖ ≤ (|dh-dj| * A + |dj| * B + |di|)*(1+|v|) := by
  rw [score_eq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_left a (abs_nonneg (dh-dj)),
    mul_le_mul_of_nonneg_left b (abs_nonneg dj),
    mul_le_mul_of_nonneg_left (Z_bound v) (abs_nonneg di)]

theorem score_bound (h : Interior C S R) (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S))
    (hr : Tendsto r l (𝓝 R)) (_hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < u n)
    (hθ : θ < π/2) (dh di dj : ℝ) :
    ∃ K > 0, ∀ᶠ n in l, ∀ v : ℝ, |u n*v| ≤ θ →
      ‖score (c n) (s n) (r n) (u n) dh di dj v‖ ≤ K*(1+|v|) := by
  obtain ⟨A,hA,f⟩ := uniform_bound (left_min h) hc (hs.mul hr) hp hθ
  obtain ⟨B,hB,g⟩ := uniform_bound (right_min h) hs (hc.mul hr).neg hp hθ
  refine ⟨|dh-dj| * A + |dj| * B + |di| + 1, by positivity, ?_⟩
  filter_upwards [f,g] with n a b
  intro v hv
  apply (score_estimate (a v hv) (b v hv) dh di dj).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end AngleScore