import QuantumCommon.IndexEntireFrame

/-! A single interior parameter detects equality of two faithful states. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B V : Sq I} {C D : Sq J} {d : I → ℝ}

theorem profile_faithful_coordinates (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile A B s = pressure (colMass V) d s := by
  have e : A = V * diagonal (fun _ : I => ((1:ℝ):ℂ)) * Vᴴ := by simp [ea]
  rw [profile_eq hv (fun _ => zero_le_one) (fun i => (hd i).le) e eb hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sharedWeight, sharedRatio, hd i]

theorem profile_faithful_pos (ha : State A) (hb : State B)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 < commonProfile A B s :=
  (commonRoot_limit ha hb).1.trans_le
    ((profile_min ha.1.posSemidef hb.1.posSemidef).2 ⟨s, hs, rfl⟩)

theorem profile_half_log_neg (ha : State A) (hb : State B) (hne : A ≠ B) :
    Real.log (commonProfile A B (1 / 2)) < 0 := by
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  apply Real.log_neg (profile_faithful_pos ha hb hs)
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  rw [profile_faithful_coordinates hv hd ea eb hs]
  exact pressure_strict ha.2 hb.2 hv hd ea eb hne

theorem profile_half_log_eq_zero_iff (ha : State A) (hb : State B) :
    Real.log (commonProfile A B (1 / 2)) = 0 ↔ A = B := by
  constructor
  · intro h
    by_contra hne
    exact (profile_half_log_neg ha hb hne).ne h
  · intro h
    have hs : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
    have hw := (colMass_sums ha.2 hb.2 ea eb).1
    have he := (congruence_equal_iff hv ea eb).mp h
    rw [profile_faithful_coordinates hv hd ea eb hs]
    simp only [pressure, he, Real.log_one, mul_zero, Real.exp_zero, mul_one, hw]

/-- A proportionality at the midpoint transports a distinct pair. No sign
assumption on the proportionality factor is necessary in this direction. -/
theorem profile_half_distinct (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : A ≠ B) {r : ℝ}
    (h : Real.log (commonProfile A B (1 / 2)) = r * Real.log (commonProfile C D (1 / 2))) :
    C ≠ D := by
  intro e
  rw [(profile_half_log_eq_zero_iff hc hd).mpr e, mul_zero] at h
  exact (profile_half_log_neg ha hb hne).ne h

end QuantumCommon
