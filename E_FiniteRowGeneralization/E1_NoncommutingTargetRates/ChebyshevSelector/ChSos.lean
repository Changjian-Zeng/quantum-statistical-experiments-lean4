import ChSosSeries

namespace ChebyshevSelector
open Polynomial Filter Topology
variable {a b : ℝ} {u v z : Polynomial ℝ}

theorem interval_series (hab : a < b) (z : ℝ[X])
    (hz : ∀ t ∈ Set.Icc a b, 0 ≤ z.eval t) :
    IntervalSeries a b z z.natDegree := by
  generalize hd : z.natDegree = d
  induction d using Nat.strong_induction_on generalizing z with
  | ind d ih =>
    obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn
      (show (Set.Icc a b).Nonempty from ⟨a,le_rfl,hab.le⟩) z.continuous.continuousOn
    let c := z.eval r
    have hc : 0 ≤ c := hz r hr
    have hz' : ∀ t ∈ Set.Icc a b, 0 ≤ (z - C c).eval t := by
      intro t ht
      rw [eval_sub,eval_C]
      exact sub_nonneg.mpr (isMinOn_iff.mp hm t ht)
    suffices h : IntervalSeries a b (z - C c) d by
      simpa only [add_sub_cancel] using h.add_const hc
    by_cases hzero : z - C c = 0
    · rw [hzero]
      exact IntervalSeries.zero a b d
    have hdeg : (z - C c).natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_C,hd,max_eq_left (Nat.zero_le d)]
    obtain ⟨u,v,hu,he,hv⟩ := factor_at_min hab hz' hr (by rw [eval_sub,eval_C]; exact sub_self _)
    rw [he] at hzero hdeg ⊢
    obtain ⟨hu',hv'⟩ := mul_ne_zero_iff.mp hzero
    rw [natDegree_mul hu' hv'] at hdeg
    have hpos := hu.degree_pos
    have hp := ih v.natDegree (by omega) v hv rfl
    exact (hp.mul hu).mono hdeg

theorem interval_sos (hab : a < b) (z : ℝ[X])
    (hz : ∀ t ∈ Set.Icc a b, 0 ≤ z.eval t) :
    ∃ N : ℕ, ∃ (e f : Fin N → ℕ) (p : Fin N → ℝ[X]),
      (∀ i, e i ≤ 1 ∧ f i ≤ 1 ∧ 2*(p i).natDegree + e i + f i ≤ z.natDegree) ∧
        z = ∑ i, (X - C a)^(e i) * (C b - X)^(f i) * (p i)^2 :=
  interval_series hab z hz

end ChebyshevSelector
