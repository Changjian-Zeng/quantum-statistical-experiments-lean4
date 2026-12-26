import DivergenceBarycenter

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter Set
open scoped ENNReal

open Real Filter Topology
variable {p : ℝ}

theorem middle_probability {p : ℝ} (hp : p ∈ middle) : p ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨l,h⟩ := hp
  constructor <;> linarith

theorem flag_denom (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) : 0 < 1-p+p*exp x :=
  add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (exp_pos _))

theorem at_finite (hp : p ∈ Ioo (0:ℝ) 1) (x r : ℝ) :
    ContinuousAt (fun s : EReal => H s p x) (r : EReal) := by
  rw [← EReal.isOpenEmbedding_coe.continuousAt_iff]
  let f (a : ℝ) := 1-p+p*exp (a*x)
  have ef (a : ℝ) (ha : a ≠ 0) : H a p x = log (f a) / a := by
    simp [H,ha,f]
  by_cases hr : r = 0
  · subst r
    have h : HasDerivAt (fun a => log (f a)) (p*x) 0 := by
      have e := ((hasDerivAt_const (0:ℝ) (1-p)).add
        ((((hasDerivAt_id' (0:ℝ)).mul_const x).exp).const_mul p)).log (flag_denom hp _).ne'
      convert e using 1
      simp
    apply continuousWithinAt_compl_self.mp
    change Tendsto (fun a : ℝ => H a p x) (𝓝[≠] 0) (𝓝 (H (0:ℝ) p x))
    have e : H (0:ℝ) p x = p*x := by simp [H]
    rw [e]
    apply h.tendsto_slope_zero.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [ef a ha]
    simp [f,div_eq_mul_inv,mul_comm]
  · have cf : Continuous f := by unfold f; fun_prop
    exact ((cf.continuousAt.log (flag_denom hp _).ne').div continuousAt_id hr).congr
      (by filter_upwards [eventually_ne_nhds hr] with a ha using (ef a ha).symm)

theorem at_upper (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    ContinuousAt (fun s => H s p x) ⊤ := by
  have h0 : 0 < p := hp.1
  have h1 : 0 < 1-p := by linarith [hp.2]
  let c := min p (1-p)
  have cp : 0 < c := lt_min h0 h1
  apply continuousWithinAt_compl_self.mp
  change Tendsto (fun s => H s p x) (𝓝[≠] ⊤) (𝓝 (H ⊤ p x))
  rw [show H ⊤ p x = max 0 x by simp [H]]
  have lim : Tendsto (fun s : EReal => log c / s.toReal + max 0 x) (𝓝[≠] ⊤)
      (𝓝 (max 0 x)) := by
    simpa using ((tendsto_const_nhds (x := log c)).div_atTop
      EReal.tendsto_toReal_atTop).add_const (max 0 x)
  have bounds : ∀ᶠ s : EReal in 𝓝[≠] ⊤,
      log c / s.toReal + max 0 x ≤ H s p x ∧ H s p x ≤ max 0 x := by
    filter_upwards [EReal.tendsto_toReal_atTop.eventually (eventually_gt_atTop 0)] with s hs
    have h := mt EReal.toReal_eq_zero_iff.mpr hs.ne'
    rw [H,ite_eq_right (show s ≠ ⊤ from fun e => h (.inr (.inl e))),
      ite_eq_right (show s ≠ ⊥ from fun e => h (.inr (.inr e))),
      ite_eq_right (show s ≠ 0 from fun e => h (.inl e))]
    let a := s.toReal * max 0 x
    have l : c * exp a ≤ 1-p+p*exp (s.toReal*x) := by
      rcases le_total x 0 with e|e
      · simp only [a,max_eq_left e,mul_zero,exp_zero,mul_one]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
      · simp only [a,max_eq_right e]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le).trans
          (le_add_of_nonneg_left h1.le)
    have u : 1-p+p*exp (s.toReal*x) ≤ exp a := by
      have e := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right 0 x) hs.le)
      have g := one_le_exp (x := a) (mul_nonneg hs.le (le_max_left _ _))
      nlinarith [mul_le_mul_of_nonneg_left e h0.le,
        mul_le_mul_of_nonneg_left g h1.le]
    have l' := log_le_log (mul_pos cp (exp_pos _)) l
    have u' := log_le_log (flag_denom hp _) u
    rw [log_mul cp.ne' (exp_pos _).ne',log_exp] at l'
    rw [log_exp] at u'
    rw [le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne',div_le_iff₀ hs,mul_comm (max 0 x)]
    exact ⟨l',u'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

theorem H_continuous (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) : Continuous fun s => H s p x := by
  apply continuous_iff_continuousAt.mpr
  intro s
  cases s using EReal.rec with
  | coe a => exact at_finite hp x a
  | top => exact at_upper hp x
  | bot =>
    have e : (fun s => H s p x) = fun s => -H (-s) p (-x) := by
      funext r
      cases r using EReal.rec with
      | top => simp [H]; grind
      | bot => simp [H]; grind
      | coe a =>
        rw [← EReal.coe_neg]
        by_cases h : a = 0 <;> simp [H,h,div_neg]
    rw [e]
    exact ((show ContinuousAt (fun s => H s p (-x)) (-(⊥ : EReal)) by
      rw [EReal.neg_bot]; exact at_upper hp _).comp (continuousAt_id.neg)).neg

end QuantumDivergenceIdentification
