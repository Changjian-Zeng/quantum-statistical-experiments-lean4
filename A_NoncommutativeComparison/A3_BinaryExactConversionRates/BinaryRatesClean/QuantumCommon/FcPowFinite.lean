import QuantumCommon.FcCost

/-! Finite feasibility in terms of common channels, supports and exact anchors. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

/-- One channel must handle both the exact rows and the support constraints.
The unanchored rows need no common positive lower spectral bound. -/
theorem fcAt_finite_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    (∃ t, FcAt X Y J t) ↔ ∃ T : CPTPMap I G,
      (∀ i ∈ J, T.apply (X i) = Y i) ∧
      ∀ i, LinearMap.range (T.apply (X i)).mulVecLin ≤ LinearMap.range (Y i).mulVecLin := by
  constructor
  · rintro ⟨t,_,T,ht⟩
    refine ⟨T,fun i hi => ?_,fun i => ?_⟩
    · exact binFlag_equal (T.apply_isQuantumState (hx i)) (hy i)
        (by simpa only [fcMass,ite_eq_left hi,Complex.ofReal_one,one_smul] using ht i)
    · exact domain_range (T.apply_posSemidef (hx i).1) (hy i).1
        (domain_of_scaled (fcMass_pos J t i) (ht i))
  · rintro ⟨T,he,hr⟩
    choose s hs using fun i =>
      domain_of_range (T.apply_posSemidef (hx i).1) (hy i).1 (hr i)
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
    let t := max 0 (s j)
    let p (i : Fin 2) := if i ∈ J then (1 : ℝ) else exp (-s i)
    have hf : FcFits X Y p := by
      refine ⟨T,fun i => ?_⟩
      unfold p
      split
      · rename_i hi
        rw [he i hi,Complex.ofReal_one,one_smul]
        exact loewnerLE_refl _
      · have h := (hs i).smul
          (show (0:ℂ) ≤ (exp (-s i) : ℂ) by exact_mod_cast (exp_pos _).le)
        rw [tiltRow,smul_sub,smul_smul,← Complex.ofReal_mul,← exp_add,
          neg_add_cancel,exp_zero,Complex.ofReal_one,one_smul] at h
        exact h
    refine ⟨t,le_max_left _ _,fcFits_mono hx hf fun i => ?_⟩
    have hi : s i ≤ t := (hj i (Finset.mem_univ i)).trans (le_max_right _ _)
    unfold p fcMass
    split
    · exact le_rfl
    · exact exp_le_exp.mpr (neg_le_neg hi)

/-- A common substate of positive mass gives an explicit empty-anchor witness. -/
theorem fcAt_empty_from_common (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {c : ℝ} (hc : 0 < c)
    (h : c ∈ commonTraces (Y 0) (Y 1)) : FcAt X Y ∅ (-log c) := by
  obtain ⟨Z,hz,h0,h1,he⟩ := h
  obtain ⟨W,hw,he'⟩ := order_normalize hz hc he.symm
  obtain ⟨T,ht⟩ := constant_state_channel I W hw
  have hu := loewnerLE_trace_re (show LoewnerLE Z (Y 0) from h0)
  rw [(hy 0).2,Complex.one_re,← he] at hu
  refine ⟨neg_nonneg.mpr (log_nonpos hc.le hu),T,fun i => ?_⟩
  rw [ht,(hx i).2,one_smul,fcMass,ite_eq_right (Finset.notMem_empty i),neg_neg,exp_log hc,he']
  fin_cases i
  · exact h0
  · exact h1

theorem fcAt_empty_of_shared (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : SharedRange (Y 0) (Y 1)) :
    ∃ t, FcAt X Y ∅ t := by
  obtain ⟨c,hc,hm⟩ := (positive_common_iff (hy 0).1 (hy 1).1).mpr h
  exact ⟨_,fcAt_empty_from_common hx hy hc hm⟩

/-- A constant preparation of the anchored row suffices under support inclusion. -/
theorem fcAt_singleton_of_range (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (j : Fin 2)
    (h : ∀ i, LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) :
    ∃ t, FcAt X Y {j} t := by
  obtain ⟨T,ht⟩ := constant_state_channel I _ (hy j)
  apply (fcAt_finite_iff hx hy).mpr
  refine ⟨T,fun i hi => ?_,fun i => ?_⟩
  · rw [Finset.mem_singleton.mp hi,ht,(hx j).2,one_smul]
  · rw [ht,(hx i).2,one_smul]
    exact h i

theorem fcAt_one_of_range (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (h : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin) :
    ∃ t, FcAt X Y {1} t := by
  apply fcAt_singleton_of_range hx hy
  intro i
  fin_cases i
  · exact h
  · exact le_rfl

end QuantumCommon
