import AcoTNegative

namespace ArithmeticCriticalObstruction
open Set Filter Topology

scoped notation "curveZ" => (fun t : ℝ => (2:ℝ) ^ (-t))

def CurveBand : Set ℝ := {z | z ∈ Icc (curveZ (2/3)) (curveZ (1/3))}

def CurveYes : Set ℝ := {z | ∃ t : ℚ, (t:ℝ) ∈ Icc (1/3:ℝ) (2/3) ∧ curveZ t = z}

def CurveNo : Set ℝ := {z | ∃ t ∈ Icc (1/3:ℝ) (2/3), Irrational t ∧ curveZ t = z}

theorem log_five_two : Irrational (Real.log 5 / Real.log 2) := by
  rintro ⟨r,hr⟩
  obtain ⟨p,q,hp,_,_,he⟩ := ratio_powers (u := 2) (v := 5) (by norm_num) (by norm_num) hr
  have he' : (5:ℕ)^q = 2^p := by exact_mod_cast he
  have hd : 2 ∣ 5^q := he' ▸ dvd_pow_self _ hp.ne'
  exact (by decide : ¬ (2:ℕ) ∣ 5) (Nat.prime_two.dvd_of_dvd_pow hd)

theorem curve_anti : StrictAnti curveZ := by
  intro a b h
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h)

theorem curve_continuous : Continuous curveZ :=
  (Real.continuous_const_rpow (a := 2)).comp continuous_neg

theorem curve_interval :
    curveZ '' Icc (1/3:ℝ) (2/3) = CurveBand := by
  refine Subset.antisymm ?_ (intermediate_value_Icc' (by norm_num) curve_continuous.continuousOn)
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨curve_anti.antitone ht.2,curve_anti.antitone ht.1⟩

theorem curve_positive_iff {t : ℝ} (ht : t ∈ Icc (1/3:ℝ) (2/3)) :
    curveZ t ∈ CurveYes ↔ ∃ r : ℚ, (r:ℝ) = t := by
  constructor
  · rintro ⟨r,_,he⟩
    exact ⟨r,curve_anti.injective he⟩
  rintro ⟨r,rfl⟩
  exact ⟨r,ht,rfl⟩

theorem curve_negative_iff {t : ℝ} (ht : t ∈ Icc (1/3:ℝ) (2/3)) :
    curveZ t ∈ CurveNo ↔ Irrational t := by
  constructor
  · rintro ⟨r,_,hr,he⟩
    rwa [← curve_anti.injective he]
  exact fun h => ⟨t,ht,h,rfl⟩

theorem curve_split : CurveBand = CurveYes ∪ CurveNo := by
  rw [← curve_interval]
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases h : Irrational t
    · exact Or.inr ((curve_negative_iff ht).mpr h)
    exact Or.inl ((curve_positive_iff ht).mpr (Classical.byContradiction h))
  rintro (⟨r,hr,rfl⟩|⟨t,ht,_,rfl⟩)
  · exact ⟨_,hr,rfl⟩
  exact ⟨_,ht,rfl⟩

theorem curve_countable : CurveYes.Countable :=
  (countable_range (fun x : ℚ => curveZ x)).mono
    (by rintro _ ⟨r,_,rfl⟩; exact ⟨r,rfl⟩)

theorem curve_uncountable : ¬CurveNo.Countable := by
  intro h
  have he := curve_countable.union h
  rw [← curve_split] at he
  change (Icc (curveZ (2/3)) (curveZ (1/3))).Countable at he
  rw [Cardinal.Real.Icc_countable_iff] at he
  exact (curve_anti (show (1/3:ℝ)<2/3 by norm_num)).not_ge he

theorem curve_dense : CurveBand ⊆ closure CurveYes := by
  rw [← curve_interval]
  rintro _ ⟨t,ht,rfl⟩
  apply mem_closure_iff.mpr
  intro U hU hu
  rw [← closure_Ioo (by norm_num : (1/3:ℝ) ≠ 2/3)] at ht
  obtain ⟨s,hs,hs'⟩ := (mem_closure_iff.mp ht) _ (hU.preimage curve_continuous) hu
  obtain ⟨r,hr,hr'⟩ := rational_near (x := s)
    (P := fun s => curveZ s ∈ U ∧ s ∈ Ioo (1/3:ℝ) (2/3))
    (((hU.preimage curve_continuous).inter isOpen_Ioo).mem_nhds ⟨hs,hs'⟩)
  exact ⟨_,hr,r,Ioo_subset_Icc_self hr',rfl⟩

theorem curve_no_open : interior CurveNo = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := curve_dense (show z ∈ CurveBand by
    rw [curve_split]; exact Or.inr (interior_subset hz))
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp h (interior CurveNo) isOpen_interior hz
  obtain ⟨r,hr,rfl⟩ := hx'
  exact (curve_negative_iff hr).mp (interior_subset hx) ⟨r,rfl⟩

end ArithmeticCriticalObstruction

