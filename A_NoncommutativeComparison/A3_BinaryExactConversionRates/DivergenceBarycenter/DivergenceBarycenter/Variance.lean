import DivergenceBarycenter.Exchange

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

open Real
variable {K : Type*} [MeasurableSpace K] {μ : Measure K}
  {f g : K → ℝ} {a b : ℝ}

def Mean (μ : Measure K) (f : K → ℝ) (a : ℝ) := Integrable f μ ∧ (∫ k, f k ∂μ) = a

theorem Mean.scale (h : Mean μ f a) (c : ℝ) : Mean μ (fun k => c*f k) (c*a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul,h.2]⟩

theorem Mean.add (h : Mean μ f a) (e : Mean μ g b) :
    Mean μ (fun k => f k + g k) (a+b) :=
  ⟨h.1.add e.1, by rw [integral_add h.1 e.1,h.2,e.2]⟩

theorem mean_const (μ : Measure K) [IsProbabilityMeasure μ] (c : ℝ) :
    Mean μ (fun _ => c) c := ⟨integrable_const _,by simp⟩

theorem Mean.rigid (h : Mean μ f a) (e : Mean μ g a) (le : f ≤ᵐ[μ] g) :
    f =ᵐ[μ] g := (integral_eq_iff_of_ae_le h.1 e.1 le).mp (h.2.trans e.2.symm)

theorem Mean.change (h : Mean μ f a) (he : ∀ᵐ k ∂μ, f k = g k) (ha : a = b) :
    Mean μ g b := ⟨h.1.congr he,(integral_congr_ae he).symm.trans (h.2.trans ha)⟩

theorem z_eq {s t : EReal} {x y : ℝ} (h : z s (1/2) x = z t (1/2) y) :
    s.toReal*x = t.toReal*y := by
  unfold z at h
  rw [div_eq_div_iff (denom half_mem _).ne' (denom half_mem _).ne'] at h
  apply Real.exp_injective
  linarith

theorem z_tanh (s : ℝ) : z s (1/2) 1 = 2 * tanh (s/2) := by
  rw [z,EReal.toReal_coe,mul_one,tanh_eq,exp_neg,
    show exp s = exp (s/2) * exp (s/2) by rw [← exp_add]; ring_nf]
  have := exp_pos (s/2)
  field_simp
  ring

theorem w_pos (s : ℝ) : 0 < w s (1/2) 1 := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [w,ite_eq_right (EReal.coe_ne_zero.mpr h.ne),z,EReal.toReal_coe,mul_one]
    exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos
      (sub_neg.mpr (exp_lt_one_iff.mpr h)) (denom half_mem _)) h
  · simp [h,w]
  · rw [w,ite_eq_right (EReal.coe_ne_zero.mpr h.ne'),z,EReal.toReal_coe,mul_one]
    exact div_pos (div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) (denom half_mem _)) h

theorem w_nonneg (s : EReal) : 0 ≤ w s (1/2) 1 := by
  induction s using EReal.rec with
  | bot => simp [w]
  | top => simp [w]
  | coe s => exact (w_pos s).le

variable [IsProbabilityMeasure μ] {s : K → EReal} {x : K → ℝ} {t : EReal} {y M : ℝ}

theorem parameter_variance (hs : Measurable s) (h : Matches μ s (fun _ => 1) t 1 H) :
    Mean μ (fun k => w (s k) (1/2) 1 * (z (s k) (1/2) 1 - z t (1/2) 1)^2) 0 := by
  obtain ⟨i,j,k⟩ := moments hs measurable_const
    (M := 1) (fun _ => ⟨zero_le_one,le_rfl⟩) h
  let a := z t (1/2) 1
  have u := Mean.scale (i _ half_mem) (a^2)
  have v := Mean.scale (j _ half_mem) (2*a)
  have l := Mean.scale (k _ half_mem) (1/2)
  apply ((u.add v).add l).change
  · apply Eventually.of_forall
    intro r
    unfold second third a
    ring
  · unfold second third a
    ring

theorem finite_parameter {r : ℝ} (hs : Measurable s)
    (h : Matches μ s (fun _ => 1) r 1 H) : ∀ᵐ k ∂μ, s k = r := by
  have v := parameter_variance hs h
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun k => mul_nonneg (w_nonneg (s k)) (sq_nonneg _)) v.1).mp v.2
  have first := (moments hs measurable_const
    (M := 1) (fun _ => ⟨zero_le_one,le_rfl⟩) h).1 _ half_mem
  have alt : ∀ᵐ k ∂μ, s k = r ∨ w (s k) (1/2) 1 = 0 := by
    filter_upwards [ae] with k hk
    rcases mul_eq_zero.mp hk with a|a
    · exact Or.inr a
    by_cases hw : w (s k) (1/2) 1 = 0
    · exact Or.inr hw
    left
    have b := z_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp a))
    generalize s k = u at b hw ⊢
    induction u using EReal.rec with
    | coe u => simpa using b
    | top => simp [w] at hw
    | bot => simp [w] at hw
  have high := w_pos r
  have eq := Mean.rigid first (mean_const μ _) (by
    filter_upwards [alt] with k hk
    rcases hk with hk|hk
    · rw [hk]
    · rw [hk]; exact high.le)
  filter_upwards [alt,eq] with k hk he
  exact hk.resolve_right fun z0 => high.ne (z0.symm.trans he)

theorem fixed_coordinate {r : ℝ} (hr : r ≠ 0) (hx : Measurable x)
    (bounds : ∀ k, x k ∈ Icc 0 M)
    (h : Matches μ (fun _ => r) x r y H) : ∀ᵐ k ∂μ, x k = y := by
  obtain ⟨i,j,_⟩ := moments measurable_const hx bounds h
  let c := z r (1/2) y
  have v : Mean μ (fun k => (z r (1/2) (x k) - c)^2) 0 := by
    apply (((Mean.scale (i _ half_mem) (-2*c*r)).add
      (Mean.scale (j _ half_mem) (-r))).add (mean_const μ (c^2))).change
    · apply Eventually.of_forall
      intro k
      simp only [second,w,ite_eq_right (EReal.coe_ne_zero.mpr hr),EReal.toReal_coe]
      field_simp
      ring
    · simp only [second,w,ite_eq_right (EReal.coe_ne_zero.mpr hr),EReal.toReal_coe,c]
      field_simp
      ring
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) v.1).mp v.2
  filter_upwards [ae] with k hk
  have e := z_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp hk))
  exact mul_left_cancel₀ (by simpa using hr : (r : EReal).toReal ≠ 0) e

end DivergenceBarycenter
