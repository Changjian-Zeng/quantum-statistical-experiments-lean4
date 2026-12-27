import AcoTCurve

namespace ArithmeticCriticalObstruction
open Set Filter Topology

variable {ι : Type} [Countable ι]

theorem curve_no_paths (S : ι → Set ℝ)
    (hp : ∀ i, (CurveBand ∩ S i).Finite ∨ (interior (CurveBand ∩ S i)).Nonempty)
    (he : ∀ t ∈ Icc (1/3:ℝ) (2/3), (∃ i, curveZ t ∈ S i) ↔ Irrational t) : False := by
  have hs (i : ι) : CurveBand ∩ S i ⊆ CurveNo := by
    rintro z ⟨hz,hi⟩
    rw [← curve_interval] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact (curve_negative_iff ht).mpr ((he t ht).mp ⟨i,hi⟩)
  have hf (i : ι) : (CurveBand ∩ S i).Countable := by
    rcases hp i with h|h
    · exact h.countable
    have h' := h.mono (interior_mono (hs i))
    rw [curve_no_open] at h'
    exact (Set.not_nonempty_empty h').elim
  apply curve_uncountable
  refine (Set.countable_iUnion hf).mono ?_
  rintro _ ⟨t,ht,h,rfl⟩
  obtain ⟨i,hi⟩ := (he t ht).mpr h
  refine mem_iUnion.mpr ⟨i,?_,hi⟩
  rw [← curve_interval]
  exact ⟨t,ht,rfl⟩

theorem curve_no_certificates (K : ι → Type) (verify : ∀ i, ℝ → K i → Prop)
    (hp : ∀ i, (CurveBand ∩ {z | ∃ k, verify i z k}).Finite ∨
       (interior (CurveBand ∩ {z | ∃ k, verify i z k})).Nonempty)
    (he : ∀ t ∈ Icc (1/3:ℝ) (2/3), (∃ i k, verify i (curveZ t) k) ↔ Irrational t) :
    False :=
  curve_no_paths (fun i => {z | ∃ k, verify i z k}) hp he

theorem curve_log (t : ℝ) : Real.log (curveZ t)⁻¹ / Real.log 2 = t := by
  change Real.log ((2:ℝ)^(-t))⁻¹ / Real.log 2 = t
  rw [Real.log_inv,Real.log_rpow (by norm_num : (0:ℝ)<2)]
  have h := Real.log_pos (show (1:ℝ)<2 by norm_num)
  field_simp

end ArithmeticCriticalObstruction

