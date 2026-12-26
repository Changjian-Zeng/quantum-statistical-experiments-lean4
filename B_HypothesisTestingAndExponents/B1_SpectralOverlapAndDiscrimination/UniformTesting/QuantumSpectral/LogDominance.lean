import QuantumSpectral.LogPrior
import QuantumSpectral.CompactDominance

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set MeasureTheory

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [Nonempty K]
  {A : K → Space m} {C : Space m}

def LogDom (A : K → Space m) (C : Space m) : Prop :=
  ∃ μ : ProbabilityMeasure K, ∀ v ∈ ratios A C, ∀ δ : ℝ, 0 < δ →
    0 ≤ ∫ x, Real.log (v x+δ) ∂(μ : Measure K)

omit [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [Nonempty K] in
theorem ratio_cont (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (v) (hv : v ∈ ratios A C) : Continuous v := by
  obtain ⟨n,f,hf,_,e⟩ := hv
  rw [funext e]
  exact (hf.continuous ka ha).div_const _

omit [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [Nonempty K] in
theorem ratio_nn (ha : ∀ i, (A i).PosSemidef)
    (v) (hv : v ∈ ratios A C) (i : K) : 0 ≤ v i := by
  obtain ⟨n,f,hf,fc,e⟩ := hv
  rw [e]
  exact div_nonneg (hf.nonneg (ha i)) fc.le

theorem log_dominance (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    : TrialMax A C ↔ LogDom A C := by
  constructor
  · intro h
    have eu : (fun _ => 1) ∈ ratios A C := ⟨0,_,empty_trial m,one_pos,fun _ => (div_one _).symm⟩
    have hit (v) (hv : v ∈ ratios A C) : ∃ i, 1 ≤ v i := by
      obtain ⟨n,f,hf,fc,e⟩ := hv
      obtain ⟨i,hi⟩ := h n f hf
      exact ⟨i,by rw [e];exact (one_le_div fc).mpr hi⟩
    exact log_measure (ratio_cont ka ha) (ratio_nn ha)
      (fun _ x _ y => ratios_mul x y) hit eu
  rintro ⟨μ,h⟩ n f hf
  obtain ⟨x,_,top⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hf.continuous ka ha).continuousOn
  refine ⟨x,?_⟩
  by_contra! bad
  have fp := (hf.nonneg (ha x)).trans_lt bad
  let v := fun i => f (A i) / f C
  have mem : v ∈ ratios A C := ⟨n,f,hf,fp,fun _ => rfl⟩
  have bound : v x < 1 := (div_lt_one fp).mpr bad
  let δ := (1-v x)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr bound)
  have pos (i) : 0 < v i + δ := add_pos_of_nonneg_of_pos (ratio_nn ha _ mem i) hd
  have hl : Continuous (fun i => Real.log (v i+δ)) :=
    ((ratio_cont ka ha _ mem).add continuous_const).log (fun i => (pos i).ne')
  have b := integral_mono (μ := (μ : Measure K))
    (hl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (Real.log (v x+δ))) (fun i =>
      Real.log_le_log (pos i) (add_le_add_left
        (div_le_div_of_nonneg_right (top (Set.mem_univ i)) fp.le) δ))
  have non := (h v mem δ hd).trans b
  simp only [integral_const,probReal_univ,one_smul] at non
  exact (Real.log_neg (pos x) (by unfold δ; linarith)).not_ge non

end QuantumSpectral
