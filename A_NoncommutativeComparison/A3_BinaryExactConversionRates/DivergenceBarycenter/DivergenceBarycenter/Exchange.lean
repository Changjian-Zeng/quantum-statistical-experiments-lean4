import DivergenceBarycenter.Flag

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

variable {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]

def MatchOn (μ : Measure K) (F : ℝ → K → ℝ) (f : ℝ → ℝ) :=
  ∀ p ∈ middle, Integrable (F p) μ ∧ (∫ k, F p k ∂μ) = f p

theorem exchange {F G : ℝ → K → ℝ} {f g : ℝ → ℝ} {B : ℝ} (h : MatchOn μ F f)
    (meas : ∀ p, Measurable (G p))
    (bound : ∀ k p, p ∈ middle → |G p k| ≤ B)
    (der : ∀ k p, p ∈ middle → HasDerivAt (fun q => F q k) (G p k) p)
    (target : ∀ p, p ∈ middle → HasDerivAt f (g p) p) : MatchOn μ G g := by
  intro p hp
  have hn := isOpen_Ioo.mem_nhds hp
  obtain ⟨i,e⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := G) (bound := fun _ => B) hn
    (by filter_upwards [hn] with q hq using (h q hq).1.aestronglyMeasurable)
    (h p hp).1 (meas p).aestronglyMeasurable
    (Eventually.of_forall fun k q hq => by rw [Real.norm_eq_abs]; exact bound k q hq)
    (integrable_const B) (Eventually.of_forall der)
  exact ⟨i,(e.congr_of_eventuallyEq
    (show f =ᶠ[𝓝 p] fun q => ∫ k, F q k ∂μ by
      filter_upwards [hn] with q hq using (h q hq).2.symm)).unique (target p hp)⟩

def Matches (μ : Measure K) (s : K → EReal) (x : K → ℝ) (t : EReal) (y : ℝ)
    (A : EReal → ℝ → ℝ → ℝ) :=
  MatchOn μ (fun p k => A (s k) p (x k)) (fun p => A t p y)

theorem moments {s : K → EReal} {x : K → ℝ} {t : EReal} {y M : ℝ}
    (hs : Measurable s) (hx : Measurable x) (bounds : ∀ k, x k ∈ Icc 0 M)
    (h : Matches μ s x t y H) :
    Matches μ s x t y w ∧ Matches μ s x t y second ∧ Matches μ s x t y third := by
  have hz (p : ℝ) : Measurable (fun k => z (s k) p (x k)) := by
    unfold z
    have := hs.ereal_toReal
    fun_prop
  have hw (p : ℝ) : Measurable (fun k => w (s k) p (x k)) := by
    exact Measurable.ite (measurableSet_eq_fun hs measurable_const) hx
      ((hz p).div hs.ereal_toReal)
  have hw' (k : K) (p : ℝ) (hp : p ∈ middle) : |w (s k) p (x k)| ≤ 4*M :=
    (w_bound _ (bounds k).1 hp).trans (by linarith [(bounds k).2])
  have e : Matches μ s x t y w := exchange h hw hw'
    (fun _ _ hp => H_deriv _ _ hp) (fun _ hp => H_deriv _ _ hp)
  have a : Matches μ s x t y second := by
    refine exchange (B := 4*M*4) e (fun p => ((hw p).mul (hz p)).neg) ?_
      (fun _ _ hp => w_deriv _ _ hp) (fun _ hp => w_deriv _ _ hp)
    intro k p hp
    simp only [second,abs_neg,abs_mul]
    gcongr
    · exact (abs_nonneg _).trans (hw' k p hp)
    · exact hw' k p hp
    · exact z_bound _ _ hp
  refine ⟨e,a,exchange (B := 2*(4*M)*4^2) a
    (fun p => (measurable_const.mul (hw p)).mul ((hz p).pow_const 2)) ?_
    (fun _ _ hp => second_deriv _ _ hp) (fun _ hp => second_deriv _ _ hp)⟩
  intro k p hp
  simp only [third,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have : 0 ≤ 4*M := (abs_nonneg _).trans (hw' k p hp)
  gcongr
  · exact hw' k p hp
  · exact z_bound _ _ hp

end DivergenceBarycenter
