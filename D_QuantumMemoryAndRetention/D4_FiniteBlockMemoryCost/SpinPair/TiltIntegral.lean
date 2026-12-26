import AngleCubic

noncomputable section
namespace AngleTilt
open Real MeasureTheory Filter Topology Set

def term (G T : ℝ → ℂ) (k : ℕ) (a t : ℝ) :=
  ((T t)^k * Complex.exp (G t + (a:ℂ)*T t)).re

def insert (G T : ℝ → ℂ) (u θ : ℝ) (k : ℕ) (a : ℝ) :=
  (2*π*u)⁻¹ * ∫ t in -θ..θ, term G T k a t

def tilt (G T : ℝ → ℂ) (u θ a : ℝ) :=
  (2*π*u)⁻¹ * ∫ t in -θ..θ, (Complex.exp (G t + (a:ℂ)*T t)).re

variable {G T : ℝ → ℂ} {θ : ℝ}

theorem term_deriv (G T : ℝ → ℂ) (k : ℕ) (a t : ℝ) :
    HasDerivAt (fun b => term G T k b t) (term G T (k+1) a t) a := by
  have hc : HasDerivAt (fun b : ℝ => (b:ℂ)*T t) (T t) a := by
    simpa using ((hasDerivAt_id' a).ofReal_comp.mul_const (T t))
  have e := (hc.const_add (G t)).cexp.const_mul ((T t)^k)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a e
  convert! h using 1
  change ((T t)^(k+1) * Complex.exp _).re =
    ((T t)^k * (Complex.exp _ * T t)).re
  rw [pow_succ,mul_assoc,mul_comm (T t)]

theorem term_continuous (hg : ContinuousOn G (Icc (-θ) θ)) (hd : ContinuousOn T (Icc (-θ) θ))
    (k : ℕ) (a : ℝ) : ContinuousOn (term G T k a) (Icc (-θ) θ) := by
  unfold term
  fun_prop

theorem term_bound (hg : ContinuousOn G (Icc (-θ) θ)) (hd : ContinuousOn T (Icc (-θ) θ))
    (k : ℕ) (a : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Icc (-θ) θ, ∀ x ∈ Icc (a-1) (a+1), ‖term G T k x t‖ ≤ B := by
  let s := Icc (a-1) (a+1) ×ˢ Icc (-θ) θ
  have g : ContinuousOn (fun p : ℝ × ℝ => G p.2) s :=
    hg.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have d : ContinuousOn (fun p : ℝ × ℝ => T p.2) s :=
    hd.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have e : ContinuousOn (fun p : ℝ × ℝ => term G T k p.1 p.2) s := by
    have a : Continuous (fun p : ℝ × ℝ => (p.1:ℂ)) := by fun_prop
    exact Complex.continuous_re.comp_continuousOn ((d.pow k).mul
      (Complex.continuous_exp.comp_continuousOn (g.add (a.continuousOn.mul d))))
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn e
  exact ⟨B,fun t ht x hx => hB (x,t) ⟨hx,ht⟩⟩

theorem integral_deriv (hg : ContinuousOn G (Icc (-θ) θ)) (hd : ContinuousOn T (Icc (-θ) θ))
    (k : ℕ) (a : ℝ) :
    HasDerivAt (fun b => ∫ t in Ioc (-θ) θ, term G T k b t)
      (∫ t in Ioc (-θ) θ, term G T (k+1) a t) a := by
  have h (j : ℕ) (x : ℝ) : IntegrableOn (term G T j x) (Ioc (-θ) θ) :=
    (term_continuous hg hd j x).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨B,hB⟩ := term_bound hg hd (k+1) a
  have m : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc (-θ) θ)) := integrable_const _
  have near : Icc (a-1) (a+1) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := term G T k) (F' := term G T (k+1)) near
    (Eventually.of_forall fun b => (h k b).aestronglyMeasurable) (h k a)
    (h (k+1) a).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hB t (Ioc_subset_Icc_self ht))
    m (Eventually.of_forall fun t x _ => term_deriv G T k x t)).2

theorem insert_deriv (ha : 0 ≤ θ) (hg : ContinuousOn G (Icc (-θ) θ))
    (hd : ContinuousOn T (Icc (-θ) θ)) (u : ℝ) (k : ℕ) (a : ℝ) :
    HasDerivAt (insert G T u θ k) (insert G T u θ (k+1) a) a := by
  unfold insert
  simp_rw [intervalIntegral.integral_of_le (neg_le_self ha)]
  exact (integral_deriv hg hd k a).const_mul _

theorem tilt_deriv (ha : 0 ≤ θ) (hg : ContinuousOn G (Icc (-θ) θ))
    (hd : ContinuousOn T (Icc (-θ) θ)) (u : ℝ) (k : ℕ) (a : ℝ) :
    iteratedDeriv k (tilt G T u θ) a = insert G T u θ k a := by
  induction k generalizing a with
  | zero => simp [tilt,insert,term]
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih,(insert_deriv ha hg hd u k a).deriv]

theorem at_zero (ha : 0 ≤ θ) (hg : ContinuousOn G (Icc (-θ) θ))
    (hd : ContinuousOn T (Icc (-θ) θ)) (u : ℝ) (k : ℕ) :
    iteratedDeriv k (tilt G T u θ) 0 =
      (2*π*u)⁻¹ * ∫ t in -θ..θ, ((T t)^k * Complex.exp (G t)).re := by
  rw [tilt_deriv ha hg hd]
  simp [insert,term]

end AngleTilt