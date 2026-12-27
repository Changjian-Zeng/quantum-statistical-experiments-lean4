import Mathlib.Basic.ENNReal.Inv

namespace StateMixtures
open scoped ENNReal

variable {E D K : Type*} {r : E → D → ℝ≥0∞} {a : ℝ≥0∞}

/-- Without a gain hypothesis, every smaller threshold can be passed. -/
theorem nested_le_iff :
    (a ≤ ⨅ d, ⨆ e, r e d) ↔ ∀ d, ∀ t < a, ∃ e, t < r e d := by
  constructor
  · intro h d t ht
    exact lt_iSup_iff.mp (ht.trans_le (h.trans (iInf_le _ d)))
  intro h
  refine le_iInf fun d => le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  exact (lt_iSup_iff.mpr (h d t ht)).le

/-- A strict bound on the outer infimum gives one margin for all targets. -/
theorem nested_lt_iff :
    (a < ⨅ d, ⨆ e, r e d) ↔ ∃ q > a, ∀ d, ∃ e, q ≤ r e d := by
  constructor
  · intro h
    obtain ⟨q,hq,hu⟩ := exists_between h
    refine ⟨q,hq,fun d => ?_⟩
    obtain ⟨e,he⟩ := lt_iSup_iff.mp (hu.trans_le (iInf_le _ d))
    exact ⟨e,he.le⟩
  rintro ⟨q,hq,h⟩
  refine hq.trans_le (le_iInf fun d => ?_)
  obtain ⟨e,he⟩ := h d
  exact he.trans (le_iSup (fun i => r i d) e)

/-- The source parameter can also change under the comparison. -/
theorem nested_gain_of_reindex
    (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ ∀ e, ∃ e', c * r e d' ≤ r e' d) :
    ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d := by
  intro d
  obtain ⟨d',c,hc,k⟩ := h d
  refine ⟨d',c,hc,?_⟩
  rw [ENNReal.mul_iSup]
  refine iSup_le fun e => ?_
  obtain ⟨e',he'⟩ := k e
  exact he'.trans (le_iSup (fun i => r i d) e')

theorem nested_gain_of_pointwise
    (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ ∀ e, c * r e d' ≤ r e d) :
    ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d := by
  apply nested_gain_of_reindex
  intro d
  obtain ⟨d',c,hc,k⟩ := h d
  exact ⟨d',c,hc,fun e => ⟨e,k e⟩⟩

variable (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d)

include h in
/-- For a finite positive threshold the local gain suffices even at equality.
The multiplier may depend on the target. -/
theorem nested_threshold_iff (ha : 0 < a) (hf : a ≠ ⊤) :
    (a ≤ ⨅ d, ⨆ e, r e d) ↔ ∀ d, ∃ e, a < r e d := by
  constructor
  · intro b d
    obtain ⟨d',c,hc,k⟩ := h d
    have u : a ≤ ⨆ e, r e d' := b.trans (iInf_le _ d')
    apply lt_iSup_iff.mp
    calc
      a = 1 * a := (one_mul a).symm
      _ < c * a := ENNReal.mul_lt_mul_left ha.ne' hf hc
      _ ≤ c * (⨆ e, r e d') := mul_le_mul_right u c
      _ ≤ _ := k
  exact fun b => le_iInf fun d => (lt_iSup_iff.mpr (b d)).le

include h in
theorem nested_one_iff :
    (1 ≤ ⨅ d, ⨆ e, r e d) ↔ ∀ d, ∃ e, 1 < r e d :=
  nested_threshold_iff h zero_lt_one ENNReal.one_ne_top

/-- A strict lower bound on an infimum is equivalent to a common larger
lower bound. The index type can be empty. -/
theorem strict_inf_iff (f : K → ℝ≥0∞) :
    (a < ⨅ k, f k) ↔ ∃ q > a, ∀ k, q ≤ f k :=
  ⟨fun b => ⟨_,b,iInf_le f⟩,fun ⟨_,hq,hf⟩ => hq.trans_le (le_iInf hf)⟩

/-- A real margin can always be chosen, also for an infinite infimum. -/
theorem strict_real_iff (t : ℝ≥0∞) :
    1 < t ↔ ∃ q : ℝ, 1 < q ∧ ENNReal.ofReal q ≤ t := by
  constructor
  · intro b
    obtain ⟨q,hq,hu⟩ := exists_between b
    have eq := ENNReal.ofReal_toReal (hu.trans_le le_top).ne
    exact ⟨q.toReal,ENNReal.one_lt_ofReal.mp (hq.trans_eq eq.symm),eq.le.trans hu.le⟩
  exact fun ⟨_,hq,k⟩ => (ENNReal.one_lt_ofReal.mpr hq).trans_le k

/-- The margin is independent of the spectral index, and may depend on the target. -/
theorem nested_uniform_iff (f : E → D → K → ℝ≥0∞)
    (hr : ∀ e d, r e d = ⨅ k, f e d k)
    (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d) :
    (1 ≤ ⨅ d, ⨆ e, r e d) ↔
      ∀ d, ∃ e, ∃ q : ℝ≥0∞, 1 < q ∧ ∀ k, q ≤ f e d k := by
  rw [nested_one_iff h]
  exact forall_congr' fun d => exists_congr fun e => by rw [hr,strict_inf_iff]

theorem nested_uniform_real_iff (f : E → D → K → ℝ≥0∞)
    (hr : ∀ e d, r e d = ⨅ k, f e d k)
    (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d) :
    (1 ≤ ⨅ d, ⨆ e, r e d) ↔
      ∀ d, ∃ e, ∃ q : ℝ, 1 < q ∧ ∀ k, ENNReal.ofReal q ≤ f e d k := by
  rw [nested_one_iff h]
  refine forall_congr' fun d => exists_congr fun e => ?_
  rw [strict_real_iff,hr]
  exact exists_congr fun _ => and_congr_right' le_iInf_iff

/-- The real ratio set may be empty and need not be closed. -/
theorem strict_table_iff (S : Set ℝ) :
    1 < sInf (ENNReal.ofReal '' S) ↔ ∃ q : ℝ, 1 < q ∧ ∀ z ∈ S, q ≤ z := by
  rw [strict_real_iff]
  refine exists_congr fun q => and_congr_right fun hq => ?_
  constructor
  · intro b z hz
    have l := b.trans (sInf_le (s := ENNReal.ofReal '' S) ⟨z,hz,rfl⟩)
    exact (ENNReal.ofReal_le_ofReal_iff'.mp l).resolve_right (zero_lt_one.trans hq).not_ge
  intro b
  apply le_sInf
  rintro _ ⟨z,hz,rfl⟩
  exact ENNReal.ofReal_le_ofReal (b z hz)

theorem nested_table_iff (S : E → D → Set ℝ)
    (hr : ∀ e d, r e d = sInf (ENNReal.ofReal '' S e d))
    (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d) :
    (1 ≤ ⨅ d, ⨆ e, r e d) ↔
      ∀ d, ∃ e, ∃ q : ℝ, 1 < q ∧ ∀ z ∈ S e d, q ≤ z := by
  rw [nested_one_iff h]
  exact forall_congr' fun d => exists_congr fun e => by rw [hr,strict_table_iff]

/-- Omitting infinite numerators and zero denominators makes the product
test valid for all extended nonnegative readings. -/
theorem spectral_ratio_le_iff (x y : K → ℝ≥0∞) :
    a ≤ sInf {z | ∃ k, x k ≠ ⊤ ∧ 0 < y k ∧ z = x k / y k} ↔
      ∀ k, a * y k ≤ x k := by
  constructor
  · intro b k
    rcases eq_or_ne (x k) ⊤ with hk|hk
    · rw [hk]
      exact le_top
    rcases eq_or_ne (y k) 0 with hy|hy
    · rw [hy,mul_zero]
      exact bot_le
    apply ENNReal.mul_le_of_le_div
    exact b.trans (sInf_le ⟨k,hk,pos_iff_ne_zero.mpr hy,rfl⟩)
  intro b
  apply le_sInf
  rintro _ ⟨k,hk,hy,rfl⟩
  exact (ENNReal.le_div_iff_mul_le (.inl hy.ne') (.inr hk)).mpr (b k)

theorem nested_ratio_iff (x : E → K → ℝ≥0∞) (y : D → K → ℝ≥0∞)
    (hr : ∀ e d, r e d =
      sInf {z | ∃ k, x e k ≠ ⊤ ∧ 0 < y d k ∧ z = x e k / y d k})
    (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d) :
    (1 ≤ ⨅ d, ⨆ e, r e d) ↔
      ∀ d, ∃ e, ∃ q : ℝ, 1 < q ∧ ∀ k, ENNReal.ofReal q * y d k ≤ x e k := by
  rw [nested_one_iff h]
  refine forall_congr' fun d => exists_congr fun e => ?_
  rw [strict_real_iff,hr]
  exact exists_congr fun _ => and_congr_right' (spectral_ratio_le_iff _ _)

/-- Uniform contraction of the denominator readings implies the gain hypothesis. -/
theorem nested_ratio_gain (x : E → K → ℝ≥0∞) (y : D → K → ℝ≥0∞)
    (hr : ∀ e d, r e d =
      sInf {z | ∃ k, x e k ≠ ⊤ ∧ 0 < y d k ∧ z = x e k / y d k})
    (hy : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ ∀ k, c * y d k ≤ y d' k) :
    ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d := by
  apply nested_gain_of_pointwise
  intro d
  obtain ⟨d',c,hc,b⟩ := hy d
  refine ⟨d',c,hc,fun e => ?_⟩
  rw [hr e d,spectral_ratio_le_iff]
  intro k
  rw [mul_comm c,mul_assoc]
  exact (mul_le_mul_right (b k) _).trans ((spectral_ratio_le_iff _ _).mp (hr e d').le k)

theorem nested_readings_iff (x : E → K → ℝ) (y : D → K → ℝ)
    (hr : ∀ e d, r e d =
      sInf (ENNReal.ofReal '' {z | ∃ k, 0 < y d k ∧ z = x e k / y d k}))
    (h : ∀ d, ∃ d', ∃ c : ℝ≥0∞, 1 < c ∧ c * (⨆ e, r e d') ≤ ⨆ e, r e d) :
    (1 ≤ ⨅ d, ⨆ e, r e d) ↔
      ∀ d, ∃ e, ∃ q : ℝ, 1 < q ∧ ∀ k, 0 < y d k → q * y d k ≤ x e k := by
  rw [nested_table_iff _ hr h]
  refine forall_congr' fun d => exists_congr fun e => exists_congr fun q =>
    and_congr_right' ?_
  constructor
  · intro b k hk
    exact (le_div_iff₀ hk).mp (b _ ⟨k,hk,rfl⟩)
  rintro b _ ⟨k,hk,rfl⟩
  exact (le_div_iff₀ hk).mpr (b k hk)

section RealSup

variable (S : Set ℝ)

theorem real_sup_le_of_upper {t : ℝ} (ht : t ∈ upperBounds S) :
    sSup (ENNReal.ofReal '' S) ≤ ENNReal.ofReal t := by
  apply sSup_le
  rintro _ ⟨z,hz,rfl⟩
  exact ENNReal.ofReal_le_ofReal (ht hz)

theorem real_sup_mem_upper (hf : sSup (ENNReal.ofReal '' S) ≠ ⊤) :
    (sSup (ENNReal.ofReal '' S)).toReal ∈ upperBounds S := by
  intro z hz
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp (le_sSup ⟨z,hz,rfl⟩)

/-- This description also covers empty and unbounded sets of block rates. -/
theorem le_real_sup_iff :
    a ≤ sSup (ENNReal.ofReal '' S) ↔ ∀ t ∈ upperBounds S, a ≤ ENNReal.ofReal t := by
  refine ⟨fun b _ ht => b.trans (real_sup_le_of_upper S ht),fun b => ?_⟩
  rcases eq_or_ne (sSup (ENNReal.ofReal '' S)) ⊤ with hf|hf
  · exact hf.symm ▸ le_top
  exact (b _ (real_sup_mem_upper S hf)).trans ENNReal.ofReal_toReal_le

theorem lt_real_sup_iff (ha : a ≠ ⊤) :
    a < sSup (ENNReal.ofReal '' S) ↔ ∀ t ∈ upperBounds S, a < ENNReal.ofReal t := by
  refine ⟨fun b _ ht => b.trans_le (real_sup_le_of_upper S ht),fun b => ?_⟩
  rcases eq_or_ne (sSup (ENNReal.ofReal '' S)) ⊤ with hf|hf
  · exact (lt_top_iff_ne_top.mpr ha).trans_eq hf.symm
  exact (b _ (real_sup_mem_upper S hf)).trans_le ENNReal.ofReal_toReal_le

theorem one_le_real_sup_iff :
    1 ≤ sSup (ENNReal.ofReal '' S) ↔ ∀ t ∈ upperBounds S, 1 ≤ t := by
  simp only [le_real_sup_iff,ENNReal.one_le_ofReal]

theorem one_lt_real_sup_iff :
    1 < sSup (ENNReal.ofReal '' S) ↔ ∀ t ∈ upperBounds S, 1 < t := by
  simp only [lt_real_sup_iff S ENNReal.one_ne_top,ENNReal.one_lt_ofReal]

theorem one_lt_real_sup_witness :
    1 < sSup (ENNReal.ofReal '' S) ↔ ∃ t ∈ S, 1 < t := by
  rw [lt_sSup_iff]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,u⟩
    exact ⟨t,ht,ENNReal.one_lt_ofReal.mp u⟩
  rintro ⟨t,ht,u⟩
  exact ⟨_,⟨t,ht,rfl⟩,ENNReal.one_lt_ofReal.mpr u⟩

theorem real_sup_eq_top_iff :
    sSup (ENNReal.ofReal '' S) = ⊤ ↔ ¬ BddAbove S := by
  constructor
  · rintro e ⟨t,ht⟩
    exact ENNReal.ofReal_ne_top (top_unique (e.ge.trans (real_sup_le_of_upper S ht)))
  intro b
  exact by_contra fun hf => b ⟨_,real_sup_mem_upper S hf⟩

theorem real_sup_of_bddAbove (hb : BddAbove S) :
    sSup (ENNReal.ofReal '' S) = ENNReal.ofReal (sSup S) := by
  rcases S.eq_empty_or_nonempty with e|hne
  · simp [e,Real.sSup_empty]
  refine le_antisymm (real_sup_le_of_upper S (fun _ hz => le_csSup hb hz)) ?_
  exact (le_real_sup_iff S).mpr fun _ ht => ENNReal.ofReal_le_ofReal (csSup_le hne ht)

end RealSup

end StateMixtures
