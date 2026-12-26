import GaussianSupport

noncomputable section
namespace GaussianRange
open Real Set Filter Topology MeasureTheory AuxiliaryRadius
set_option maxHeartbeats 1800000

variable {u v A c : ℝ}

def peak (u v : ℝ) (μ : Measure ℝ) := ⨆ x : ℝ, blend μ u x / blend μ v x

def values (u v A : ℝ) : Set ℝ :=
  {s | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, |y| ≤ A) ∧ peak u v μ = s}

theorem peak_iff (hu : 0 < u) (hv : u < v) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    peak u v μ ≤ c ↔ ∀ x, blend μ u x ≤ c * blend μ v x := by
  rw [ratio_form hu hv]
  have upper : ∀ x, blend μ u x ≤ exp ((log v-log u)/2) * blend μ v x := by
    intro x
    rw [blend,blend,← integral_const_mul]
    apply integral_mono (curve_integrable hu _ _) ((curve_integrable (hu.trans hv) _ _).const_mul _)
    intro y
    change curve u (x-y) ≤ exp ((log v-log u)/2) * curve v (x-y)
    rw [curve,curve,← exp_add,exp_le_exp]
    have d := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hu hv.le) (sq_nonneg (x-y))
    linear_combination d / 2
  have b : BddAbove (range fun x => blend μ u x / blend μ v x) :=
    ⟨_,forall_mem_range.mpr ((ratio_form hu hv _).mp upper)⟩
  exact ciSup_le_iff b

theorem minimum_iff (hu : 0 < u) (hv : u < v) :
    IsLeast (values u v A) c ↔ IsLeast {t | Admits u v A t} c := by
  constructor
  · rintro ⟨⟨μ,hm,hs,rfl⟩,l⟩
    refine ⟨⟨μ,hm,hs,(peak_iff hu hv μ).mp le_rfl⟩,?_⟩
    rintro t ⟨ν,hn,hb,h⟩
    exact (l (show peak u v ν ∈ values u v A from ⟨ν,hn,hb,rfl⟩)).trans ((peak_iff hu hv ν).mpr h)
  rintro ⟨⟨μ,hm,hs,h⟩,l⟩
  refine ⟨⟨μ,hm,hs,le_antisymm ((peak_iff hu hv μ).mpr h)
    (l ⟨μ,hm,hs,(peak_iff hu hv μ).mp le_rfl⟩)⟩,?_⟩
  rintro _ ⟨ν,hn,hb,rfl⟩
  exact l ⟨ν,hn,hb,(peak_iff hu hv ν).mp le_rfl⟩

theorem minimizers (hu : 0 < u) (hv : u < v) {B : ℝ} (hB : 0 < B)
    (lt : B < log (√(v/u))) :
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ Icc (-(optimum u v B)) (optimum u v B) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ y ∂μ, |y| ≤ optimum u v B) →
        peak u v μ = exp B → ∀ᵐ y ∂μ, y ∈ S := by
  obtain ⟨S,fin,sub,test⟩ := common_support hu hv (positive hu hv hB lt)
  exact ⟨S,fin,sub,fun μ h hμ e => test μ h hμ ((peak_iff hu hv μ).mp e.le)⟩
end GaussianRange
