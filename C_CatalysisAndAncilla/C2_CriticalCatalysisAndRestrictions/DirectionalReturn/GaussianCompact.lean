import GaussianThreshold
noncomputable section
namespace GaussianRange
open Real Filter Topology LatticeReturn AuxiliaryRadius SymmetricReturn MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 2000000

abbrev Law (R : ℝ) := ProbabilityMeasure (Band R)

def excess (R A : ℝ) : C(Band R,ℝ) :=
  ⟨fun y => max (|(y:ℝ)|-A) 0,by fun_prop⟩

def family (R u v B : ℝ) : Set (Law R) :=
  {μ | ∀ x : ℝ, (∫ y : Band R, kernel u v B (x-(y:ℝ)) ∂(μ : Measure (Band R))) ≤ 0}

theorem compact_family (R u v B : ℝ) : IsCompact (family R u v B) := by
  have cl (x : ℝ) : IsClosed {μ : Law R |
      (∫ y : Band R, kernel u v B (x-(y:ℝ)) ∂(μ : Measure (Band R))) ≤ 0} := by
    let f : C(Band R,ℝ) := ⟨fun y => kernel u v B (x-(y:ℝ)),
      (kernel_cont _ _ _).comp (continuous_const.sub continuous_subtype_val)⟩
    exact isClosed_le (ProbabilityMeasure.continuous_integral_continuousMap f) continuous_const
  unfold family
  rw [Set.ofPred_forall]
  exact (isClosed_iInter cl).isCompact

variable {R u v B A r : ℝ}

theorem discrete {m : ℕ} (P : Profile m) (y : Fin m → Band R) :
    ∃ μ : Law R, ∀ f : Band R → ℝ, Continuous f →
      (∫ a, f a ∂(μ : Measure (Band R))) = ∑ i, P.p i * f (y i) := by
  let a := fun i => ENNReal.ofReal (P.p i) • Measure.dirac (y i)
  have h : IsProbabilityMeasure (∑ i, a i) := by
    constructor
    rw [FunLike.coe_sum,Finset.sum_apply]
    simp [a,← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.nonneg i),P.total]
  refine ⟨⟨_,h⟩,fun f cf => ?_⟩
  change (∫ b, f b ∂∑ i, a i) = _
  rw [integral_finsetSum_measure]
  · simp [a,integral_smul_measure,ENNReal.toReal_ofReal,P.nonneg]
  intro i _
  exact (integrable_dirac (f:=f) (a:=y i) (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem approximate (h : r ∈ feasible u v B) (hr : r ≤ R) (ha : A ≤ r) :
    ∃ μ ∈ family R u v B, (∫ y, excess R A y ∂(μ : Measure (Band R))) ≤ r-A := by
  obtain ⟨_,m,P,_,hb,t⟩ := h
  let y := fun i => (⟨P.y i,abs_le.mp ((hb i).trans hr)⟩ : Band R)
  obtain ⟨μ,hμ⟩ := discrete P y
  refine ⟨μ,fun x => ?_,?_⟩
  · rw [hμ (fun z => kernel u v B (x-(z:ℝ))) ((kernel_cont _ _ _).comp
      (continuous_const.sub continuous_subtype_val))]
    have e := t x
    unfold Profile.mix at e
    simp only [kernel,y,mul_sub,Finset.sum_sub_distrib,mul_left_comm (P.p _) (exp B)]
    rw [← Finset.mul_sum,sub_nonpos]
    exact e.le
  rw [hμ _ (excess R A).continuous]
  calc
    _ ≤ ∑ i, P.p i * (r-A) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (max_le (sub_le_sub_right (hb i) A) (sub_nonneg.mpr ha))
        (P.nonneg i)
    _ = _ := by rw [← Finset.sum_mul,P.total,one_mul]

theorem realized (hu : 0 < u) (hv : u < v) (hp : 0 < B) :
    Admits u v (optimum u v B) (exp B) := by
  let a := optimum u v B
  let R := a+1
  let e := fun μ : Law R => ∫ y, excess R a y ∂(μ : Measure (Band R))
  have approx (δ : ℝ) (hd : 0 < δ) : ∃ μ ∈ family R u v B, e μ < δ := by
    obtain ⟨r,hr,ht⟩ := exists_lt_of_csInf_lt (feasible_exists hu hv hp)
      (show a < a+min 1 δ from lt_add_of_pos_right _ (by positivity))
    have ha : a ≤ r := csInf_le (below _ _ _) hr
    obtain ⟨μ,hμ,he⟩ := approximate hr
      (show r ≤ R by unfold R;linarith [min_le_left (1:ℝ) δ]) ha
    exact ⟨μ,hμ,he.trans_lt (by linarith [min_le_right (1:ℝ) δ])⟩
  obtain ⟨μ₀,h₀,_⟩ := approx 1 one_pos
  obtain ⟨μ,hμ,least⟩ := (compact_family R u v B).exists_isMinOn ⟨μ₀,h₀⟩
    (show Continuous e from ProbabilityMeasure.continuous_integral_continuousMap (excess R a)).continuousOn
  let ν := (μ : Measure (Band R))
  have pos (y : Band R) : 0 ≤ excess R a y := le_max_right _ _
  have zero : e μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg pos)
    by_contra! bad
    obtain ⟨w,hw,l⟩ := approx _ bad
    exact l.not_ge (least hw)
  have fi : Integrable (excess R a) ν :=
    (excess R a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ae := (integral_eq_zero_iff_of_nonneg pos fi).mp zero
  have sub : Measurable (fun y : Band R => (y:ℝ)) := measurable_subtype_coe
  have pm : IsProbabilityMeasure (ν.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff sub.aemeasurable).mpr (inferInstanceAs
      (IsProbabilityMeasure (μ : Measure (Band R))))
  refine ⟨ν.map Subtype.val,pm,?_,fun x => ?_⟩
  · apply (ae_map_iff sub.aemeasurable
      (show MeasurableSet {t : ℝ | |t| ≤ optimum u v B} from
        measurableSet_le measurable_id.abs measurable_const)).mpr
    filter_upwards [ae] with y hy
    exact sub_nonpos.mp ((le_max_left _ (0:ℝ)).trans
      (show excess R a y ≤ 0 from le_of_eq hy))
  have h₁ : Continuous (fun y : ℝ => kernel u v B (x-y)) :=
    (kernel_cont _ _ _).comp (continuous_const.sub continuous_id)
  have t : (∫ y : ℝ, kernel u v B (x-y) ∂ν.map Subtype.val) ≤ 0 := by
    rw [integral_map sub.aemeasurable h₁.aestronglyMeasurable]
    exact hμ x
  change (∫ y : ℝ, curve u (x-y) - exp B * curve v (x-y) ∂ν.map Subtype.val) ≤ 0 at t
  rw [integral_sub (curve_integrable hu _ x) ((curve_integrable (hu.trans hv) _ x).const_mul _),
    integral_const_mul,sub_nonpos] at t
  exact t

end GaussianRange
