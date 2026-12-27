import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Integer powers, positive block ratios and rounded real rates
for families of scalar overlaps, including the singular endpoints. -/
namespace QuantumCommon

theorem outer_power_ratio {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    u ^ n ≤ v ^ m ↔ u = 0 ∨ v = 1 ∨
      (0 < u ∧ 0 < v ∧ v < 1 ∧ (m : ℝ) / n ≤ Real.log u / Real.log v) := by
  rcases hu.eq_or_lt with e | pu
  · rw [← e,zero_pow hn.ne']
    exact iff_of_true (pow_nonneg hv m) (Or.inl rfl)
  rcases hv'.eq_or_lt with e | lv
  · rw [e,one_pow]
    exact iff_of_true (pow_le_one₀ hu hu') (Or.inr (Or.inl rfl))
  rcases hv.eq_or_lt with e | pv
  · rw [← e,zero_pow hm.ne']
    simp [pu.ne',not_le.mpr (pow_pos pu n)]
  have pn : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [pu.ne',lv.ne,pu,pv,lv,false_or,true_and]
  rw [← Real.log_le_log_iff (pow_pos pu n) (pow_pos pv m),Real.log_pow,Real.log_pow,
    le_div_iff_of_neg (Real.log_neg pv lv),div_mul_eq_mul_div,le_div_iff₀ pn,mul_comm (Real.log u)]

theorem outer_power_floor {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ 0 < ⌊t * n⌋₊ ∧ t - ε < (⌊t * n⌋₊ : ℝ) / n := by
  have p := lt_min ht he
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (1 / min t ε))
  obtain ⟨a,b⟩ := max_lt_iff.mp hn
  have pn : (0 : ℝ) < n := lt_of_le_of_lt (Nat.cast_nonneg N) a
  have e := (div_lt_iff₀ p).mp b
  have k := Nat.lt_floor_add_one (t * n)
  refine ⟨n,by exact_mod_cast a.le,Nat.cast_pos.mp pn,?_,(lt_div_iff₀ pn).mpr ?_⟩
  · apply Nat.cast_pos (α := ℝ) |>.mp
    linarith only [k,e,mul_le_mul_of_nonneg_left (min_le_left t ε) pn.le]
  · linarith only [k,e,mul_le_mul_of_nonneg_left (min_le_right t ε) pn.le]

variable {τ : Type} {u v : τ → ℝ} {t : ℝ}

theorem outer_power_approx (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1) (ht : 0 < t) :
    (∀ ε : ℝ, 0 < ε → ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ t - ε < (m : ℝ) / n ∧
      ∀ i, u i ^ n ≤ v i ^ m) ↔
    ∀ i, u i = 0 ∨ v i = 1 ∨
      (0 < u i ∧ 0 < v i ∧ v i < 1 ∧ t ≤ Real.log (u i) / Real.log (v i)) := by
  constructor
  · intro h i
    by_cases r : t ≤ Real.log (u i) / Real.log (v i)
    · obtain ⟨n,m,hn,hm,_,q⟩ := h t ht
      rcases (outer_power_ratio (hu i) (hu' i) (hv i) (hv' i) hn hm).mp (q i) with a|b|⟨a,b,c,_⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr ⟨a,b,c,r⟩)
    · obtain ⟨n,m,hn,hm,e,q⟩ := h _ (sub_pos.mpr (lt_of_not_ge r))
      rcases (outer_power_ratio (hu i) (hu' i) (hv i) (hv' i) hn hm).mp (q i) with a|b|⟨_,_,_,d⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · linarith only [e,d]
  · intro h ε he
    obtain ⟨n,_,hn,hm,r⟩ := outer_power_floor ht he 0
    refine ⟨n,⌊t * n⌋₊,hn,hm,r,fun i => ?_⟩
    apply (outer_power_ratio (hu i) (hu' i) (hv i) (hv' i) hn hm).mpr
    have pn : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have l := (div_le_iff₀ pn).mpr (Nat.floor_le (mul_nonneg ht.le pn.le))
    exact (h i).imp_right fun r => r.imp_right fun p => ⟨p.1,p.2.1,p.2.2.1,l.trans p.2.2.2⟩

theorem outer_power_rate (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1) (ht : 0 ≤ t) :
    (∀ n : ℕ, 0 < n → ∀ i, u i ^ n ≤ v i ^ ⌊t * n⌋₊) ↔
    ∀ i, t = 0 ∨ u i = 0 ∨ v i = 1 ∨
      (0 < u i ∧ 0 < v i ∧ v i < 1 ∧ t ≤ Real.log (u i) / Real.log (v i)) := by
  constructor
  · intro h i
    rcases ht.eq_or_lt with e | p
    · exact Or.inl e.symm
    right
    refine (outer_power_approx hu hu' hv hv' p).mp ?_ i
    intro ε he
    obtain ⟨n,_,hn,hm,r⟩ := outer_power_floor p he 0
    exact ⟨n,_,hn,hm,r,h n hn⟩
  · intro h n hn i
    by_cases hm : ⌊t * n⌋₊ = 0
    · rw [hm,pow_zero]
      exact pow_le_one₀ (hu i) (hu' i)
    apply (outer_power_ratio (hu i) (hu' i) (hv i) (hv' i) hn (Nat.pos_of_ne_zero hm)).mpr
    have pn : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have l := (div_le_iff₀ pn).mpr (Nat.floor_le (mul_nonneg ht pn.le))
    rcases h i with e | r
    · simp [e] at hm
    exact r.imp_right fun q => q.imp_right fun p => ⟨p.1,p.2.1,p.2.2.1,l.trans p.2.2.2⟩

theorem outer_power_eventual (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1) (ht : 0 ≤ t) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i, u i ^ n ≤ v i ^ ⌊t * n⌋₊) ↔
    ∀ i, t = 0 ∨ u i = 0 ∨ v i = 1 ∨
      (0 < u i ∧ 0 < v i ∧ v i < 1 ∧ t ≤ Real.log (u i) / Real.log (v i)) := by
  constructor
  · rintro ⟨N,h⟩ i
    rcases ht.eq_or_lt with e | p
    · exact Or.inl e.symm
    right
    refine (outer_power_approx hu hu' hv hv' p).mp ?_ i
    intro ε he
    obtain ⟨n,hnN,hn,hm,r⟩ := outer_power_floor p he N
    exact ⟨n,_,hn,hm,r,h n hnN⟩
  · exact fun h => ⟨1,(outer_power_rate hu hu' hv hv' ht).mpr h⟩

end QuantumCommon
