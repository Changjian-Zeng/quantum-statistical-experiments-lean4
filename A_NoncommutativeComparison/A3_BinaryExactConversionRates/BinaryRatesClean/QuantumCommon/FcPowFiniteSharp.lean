import QuantumCommon.FcPowFinite

/-! Sharpness of the support assumptions for finite feasibility. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

/-- A common input mass survives at least at the minimum retention. -/
theorem fcAt_common_push {t c : ℝ} (h : FcAt X Y J t)
    (hm : c ∈ commonTraces (X 0) (X 1)) :
    exp (-t) * c ∈ commonTraces (Y 0) (Y 1) := by
  obtain ⟨ht,T,hT⟩ := h
  obtain ⟨W,hw,h0,h1,he⟩ := hm
  have hp := T.apply_posSemidef hw
  have hb (i : Fin 2) (hi : LoewnerLE W (X i)) :
      LoewnerLE ((exp (-t):ℂ) • T.apply W) (Y i) := by
    have hl : exp (-t) ≤ fcMass J t i := by
      unfold fcMass
      split
      · simpa using (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
      · exact le_rfl
    refine loewnerLE_trans ?_
      (loewnerLE_trans (loewnerLE_smul_of_nonneg (fcMass_pos J t i).le
        (T.apply_loewnerLE hi)) (hT i))
    rw [LoewnerLE,← sub_smul,← Complex.ofReal_sub]
    exact hp.smul (by exact_mod_cast (sub_nonneg.mpr hl))
  refine ⟨_,hp.smul (show (0:ℂ) ≤ (exp (-t):ℂ) by exact_mod_cast (exp_pos _).le),
    hb 0 h0,hb 1 h1,?_⟩
  rw [trace_smul,T.apply_trace,smul_eq_mul,Complex.re_ofReal_mul,he]

theorem fcAt_shared_target (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    {t : ℝ} (h : FcAt X Y J t) : SharedRange (Y 0) (Y 1) := by
  obtain ⟨c,hc,hm⟩ := (positive_common_iff (hx 0).1 (hx 1).1).mpr hs
  exact (positive_common_iff (hy 0).1 (hy 1).1).mp
    ⟨_,mul_pos (exp_pos _) hc,fcAt_common_push h hm⟩

theorem fcAt_empty_iff_of_shared (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1)) :
    (∃ t, FcAt X Y ∅ t) ↔ SharedRange (Y 0) (Y 1) :=
  ⟨fun ⟨_,h⟩ => fcAt_shared_target hx hy hs h,fcAt_empty_of_shared hx hy⟩

theorem fcAt_one_iff_of_range (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin) :
    (∃ t, FcAt X Y {1} t) ↔
      LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin := by
  refine ⟨fun h => ?_,fcAt_one_of_range hx hy⟩
  obtain ⟨T,he,hr⟩ := (fcAt_finite_iff hx hy).mp h
  rw [← he 1 (Finset.mem_singleton_self _)]
  exact (channel_range_mono T (hx 1).1 (hx 0).1 hs).trans (hr 0)

/-- For identical inputs the common-mass test at the actual retention is exact. -/
theorem fcAt_empty_iff_of_equal (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (he : X 0 = X 1) (t : ℝ) :
    FcAt X Y ∅ t ↔ exp (-t) ∈ commonTraces (Y 0) (Y 1) := by
  constructor
  · intro h
    have hm : 1 ∈ commonTraces (X 0) (X 1) := by
      refine ⟨X 0,(hx 0).1,?_,?_,?_⟩
      · rw [sub_self]; exact PosSemidef.zero
      · rw [he,sub_self]; exact PosSemidef.zero
      · rw [(hx 0).2,Complex.one_re]
    simpa only [mul_one] using fcAt_common_push h hm
  · intro h
    simpa only [log_exp,neg_neg] using fcAt_empty_from_common hx hy (exp_pos _) h

end QuantumCommon
