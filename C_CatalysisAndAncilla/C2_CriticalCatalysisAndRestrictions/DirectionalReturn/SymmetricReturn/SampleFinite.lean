import SymmetricReturn.Core

noncomputable section
namespace SymmetricReturn
open Real MeasureTheory Set Metric

namespace Sampling
variable {A R δ : ℝ} {f g : ℝ → ℝ → ℝ}

theorem cover_bound (T : Finset ℝ) (inside : ∀ a ∈ T, |a| ≤ A)
    (hg : ∀ x : ℝ, IntegrableOn (g x) (Icc (-A) A) volume)
    (approx : ∀ x : ℝ, |x| ≤ R → ∀ a : ℝ, |a| ≤ A → ∀ y : ℝ, |y| ≤ A →
      dist y a < δ → f x a ≤ g x y)
    (U : Set ℝ) (meas : MeasurableSet U) (sub : U ⊆ Icc (-A) A)
    (cover : ∀ y ∈ U, ∃ a ∈ T, y ∈ ball a δ) :
    ∃ p : ℝ → ℝ, (∀ a ∈ T, 0 ≤ p a) ∧
      ∀ x : ℝ, |x| ≤ R → ∑ a ∈ T, p a * f x a ≤ ∫ y in U, g x y := by
  induction T using Finset.induction_on generalizing U with
  | empty =>
    have e : U = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨_,h,_⟩ := cover y hy
      exact Finset.notMem_empty _ h
    exact ⟨fun _ => 0,by simp [e]⟩
  | @insert a T ha ih =>
    let V := U ∩ ball a δ
    have mv : MeasurableSet V := meas.inter measurableSet_ball
    have vu : V ⊆ U := Set.inter_subset_left
    have rest : ∀ y ∈ U \ V, ∃ b ∈ T, y ∈ ball b δ := by
      rintro y ⟨hy,ny⟩
      obtain ⟨b,hb,h⟩ := cover y hy
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (ny ⟨hy,h⟩).elim
      exact ⟨b,hb,h⟩
    obtain ⟨p,hp,bd⟩ := ih (fun b hb => inside _ (Finset.mem_insert_of_mem hb))
      _ (meas.diff mv) (fun y hy => sub hy.1) rest
    let q := fun b => if b = a then volume.real V else p b
    have eq (b : ℝ) (hb : b ∈ T) : q b = p b :=
      ite_eq_right (fun e : b = a => ha (e ▸ hb))
    refine ⟨q,?_,?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · simp only [q,ite_true]
        exact measureReal_nonneg
      rw [eq b hb]
      exact hp _ hb
    intro x hx
    have c : IntegrableOn (fun _ => f x a) V volume :=
      (continuous_const.integrableOn_Icc).mono_set (vu.trans sub)
    have one := setIntegral_mono_on c ((hg x).mono_set (vu.trans sub)) mv
      (fun y hy => approx _ hx _ (inside _ (Finset.mem_insert_self a T)) y
        (abs_le.mpr (sub hy.1)) (Metric.mem_ball.mp hy.2))
    rw [setIntegral_const,smul_eq_mul] at one
    have rem := bd x hx
    rw [setIntegral_sdiff mv ((hg x).mono_set sub) vu] at rem
    rw [Finset.sum_insert ha,show q a = volume.real V from ite_eq_left rfl,
      Finset.sum_congr (s₂ := T) (g := fun b => p b * f x b) rfl
        (fun b hb => by rw [eq b hb])]
    linarith

theorem margin (ha : 0 < A) (hr : 0 < R) (hf : Continuous (Function.uncurry f))
    (h : ∀ x : ℝ, |x| ≤ R → (∫ y in Icc (-A) A, f x y) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x| ≤ R → (∫ y in Icc (-A) A, f x y + ε) < 0 := by
  let F := fun x => ∫ y in Icc (-A) A, f x y
  have fc : Continuous F := by
    have k : Continuous (fun x => ∫ y in (-A)..A, f x y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_const
    simpa only [F,intervalIntegral.integral_of_le (by linarith : -A ≤ A),
      integral_Icc_eq_integral_Ioc] using k
  obtain ⟨a,ha',top⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-R) R)
    ⟨0,by simp [hr.le]⟩ fc.continuousOn
  have neg : F a < 0 := h a (abs_le.mpr ha')
  let ε := -F a / (4*A)
  have he : 0 < ε := div_pos (neg_pos.mpr neg) (by positivity)
  refine ⟨ε,he,fun x hx => ?_⟩
  have k : F x ≤ F a := top (abs_le.mp hx)
  have cont : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  rw [integral_add cont.integrableOn_Icc (continuous_const.integrableOn_Icc),
    setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ A - -A)]
  change F x + _ < 0
  have eq : ε*(4*A) = -F a := div_mul_cancel₀ _ (by positivity)
  linarith

end Sampling

theorem sample_negative {A R : ℝ} (ha : 0 < A) (hr : 0 < R)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (h : ∀ x : ℝ, |x| ≤ R → (∫ y in Set.Icc (-A) A, f x y) < 0) :
    ∃ (m : ℕ) (p y : Fin m → ℝ), (∀ i, 0 < p i) ∧ (∀ i, |y i| ≤ A) ∧
      ∀ x : ℝ, |x| ≤ R → ∑ i, p i * f x (y i) < 0 := by
  obtain ⟨ε,he,neg⟩ := Sampling.margin ha hr hf h
  have k : IsCompact (Icc (-R) R ×ˢ Icc (-A) A) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hd,close⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  obtain ⟨T,sub,fin,cover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := -A) (b := A)).totallyBounded δ hd
  let g := fun x y => f x y + ε
  have hg (x : ℝ) : IntegrableOn (g x) (Icc (-A) A) volume := by
    have cont : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    exact (cont.add continuous_const).integrableOn_Icc
  have approx (x : ℝ) (hx : |x| ≤ R) (a : ℝ) (ha' : |a| ≤ A)
      (y : ℝ) (hy : |y| ≤ A) (le : dist y a < δ) : f x a ≤ g x y := by
    have c : dist (f x a) (f x y) < ε :=
      close (x,a) ⟨abs_le.mp hx,abs_le.mp ha'⟩ (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩
        (by rw [dist_prod_same_left,dist_comm]; exact le)
    rw [Real.dist_eq] at c
    unfold g
    linarith [(abs_lt.mp c).2]
  have inside (a : ℝ) (ha' : a ∈ fin.toFinset) : |a| ≤ A :=
    abs_le.mpr (sub (fin.mem_toFinset.mp ha'))
  have net (y : ℝ) (hy : y ∈ Icc (-A) A) : ∃ a ∈ fin.toFinset, y ∈ ball a δ := by
    obtain ⟨a,ha',mem⟩ := Set.mem_iUnion₂.mp (cover hy)
    exact ⟨a,fin.mem_toFinset.mpr ha',mem⟩
  obtain ⟨p,hp,bound⟩ := Sampling.cover_bound fin.toFinset inside hg approx _
    measurableSet_Icc Set.Subset.rfl net
  let s := fin.toFinset.filter (fun a => 0 < p a)
  let e := s.equivFin.symm
  refine ⟨s.card,fun i => p (e i),fun i => (e i).val,fun i =>
    (Finset.mem_filter.mp (e i).property).2,fun i => inside _ (Finset.mem_filter.mp (e i).property).1,?_⟩
  intro x hx
  have sum := Equiv.sum_comp e (fun a : s => p a * f x a)
  rw [Finset.sum_coe_sort s (fun a => p a * f x a)] at sum
  refine sum.trans_lt (lt_of_eq_of_lt ?_ ((bound x hx).trans_lt (neg x hx)))
  exact Finset.sum_filter_of_ne (fun a ha' hne => lt_of_le_of_ne (hp _ ha')
    (fun eq => hne (by rw [← eq,zero_mul])))

end SymmetricReturn
