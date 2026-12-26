import QuantumCommon.DriftPartial

noncomputable section
namespace QuantumCommon

variable {G : ℝ × ℝ × ℝ → ℝ} {V r R : ℝ}

theorem drift_smooth_of_twice (hR : 0 < R) (h : ContDiffAt ℝ 2 G (V,V,r)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∃ D H P Q : ℝ → ℝ → ℝ → ℝ,
      DriftSmooth (fun t f z => G (t,f,z)) D H P Q V r ε := by
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp (h.eventually (by norm_num))
  let ε := min R (δ/2)
  let D := driftPartial G (0,0,1)
  have hbox (t f z : ℝ) (ht : |t-V| ≤ ε) (hf : |f-V| ≤ ε) (hz : |z-r| ≤ ε) :
      ContDiffAt ℝ 2 G (t,f,z) := by
    apply hlocal
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
    have he : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨ht.trans_lt he,hf.trans_lt he,hz.trans_lt he⟩
  have hd (t f z : ℝ) (ht : |t-V| ≤ ε) (hf : |f-V| ≤ ε) (hz : |z-r| ≤ ε) :
      DifferentiableAt ℝ D (t,f,z) :=
    (drift_partial_smooth _ (hbox t f z ht hf hz)).differentiableAt (by norm_num)
  have hD : ContDiffAt ℝ 1 D (V,V,r) := drift_partial_smooth _ h
  refine ⟨ε,by unfold ε; positivity,min_le_left _ _,
    (fun t f z => D (t,f,z)),
    (fun t f z => driftPartial D (0,0,1) (t,f,z)),
    (fun t f z => driftPartial D (1,0,0) (t,f,z)),
    (fun t f z => driftPartial D (0,1,0) (t,f,z)),?_⟩
  exact ⟨fun t f z a b c =>
      drift_partial_z ((hbox t f z a b c).differentiableAt (by norm_num)),
    fun t f z a b c => drift_partial_z (hd t f z a b c),
    fun t f z a b c => drift_partial_t (hd t f z a b c),
    fun t f z a b c => drift_partial_f (hd t f z a b c),
    drift_partial_continuous (0,0,1) hD,
    drift_partial_continuous (1,0,0) hD,
    drift_partial_continuous (0,1,0) hD⟩

end QuantumCommon
