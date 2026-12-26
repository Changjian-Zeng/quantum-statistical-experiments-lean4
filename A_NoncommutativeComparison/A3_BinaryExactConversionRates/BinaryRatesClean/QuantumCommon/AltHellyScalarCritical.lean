import QuantumCommon.AltHellyScalar

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {c p : ℝ}

/-- Below the critical scale every anchored matrix fails the same scalar
    test by at least the scale allowance. -/
theorem altScalar_failure {u : WinFace X} {v : WinFace Y}
    {j : Fin n → AltInterval × AltSphere u.W} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hu : ∀ C ∈ altDomain u v, altScalar u v j w p C ≤ 0)
    (hc : 0 < c) (hlt : c < p) {L : ℝ} (hf : WinFits u v c L)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) :
    altScalar u v j w c C ≤ -winAllowance L (p / c) := by
  have he := altScalar_raise j hw hs hc ((one_lt_div hc).mpr hlt) hf hC
  rw [mul_div_cancel₀ _ hc.ne'] at he
  rw [← zero_sub]
  exact le_sub_iff_add_le.mpr (he.trans (hu C hC))

/-- One channel and one fixed weighted sum of unit-vector tests decide
    feasibility simultaneously for every admissible scale. For an interior
    threshold every positive-weight direction vanishes on all channels
    feasible at that threshold. -/
theorem altScalar_critical (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ (p : ℝ) (Ψ : CPTPMap u.W v.W)
      (j : Fin (altDim u.W v.W) → AltInterval × AltSphere u.W)
      (w : Fin (altDim u.W v.W) → ℝ),
      1 ≤ p ∧ p ≤ altScale u v ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ c : ℝ, 1 ≤ c →
        (WinMeets u v Ψ c ↔ p ≤ c) ∧
        ((∃ Φ, WinMeets u v Φ c) ↔ p ≤ c) ∧
        ((∃ C ∈ altDomain u v, 0 ≤ altScalar u v j w c C) ↔ p ≤ c) ∧
        (0 ≤ altScalar u v j w c (choiOnPairs Ψ.toLinearMap) ↔ p ≤ c) ∧
        (p < c → 0 < altScalar u v j w c (choiOnPairs Ψ.toLinearMap))) ∧
      (1 < p →
        (∀ C ∈ altDomain u v, altScalar u v j w p C ≤ 0) ∧
        ∀ i, 0 < w i → ∀ Φ, WinMeets u v Φ p →
          altLine u v p (j i).1 (choiOnPairs Φ.toLinearMap) *ᵥ (j i).2.val = 0) := by
  obtain ⟨p,hp,hb,hz,ht⟩ := altScale_threshold hx hy u v
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨Ψ,hΨ⟩ := (ht p hp).1.mpr le_rfl
  have hΨ' := (altLevel_channel (hx 0).1 (hy 0).1 u v hp Ψ).mpr hΨ
  obtain ⟨j,w,hw,hs,hu⟩ := altScalar_support u v (altDomain_nonempty hx hy u v) hp0
  have hzero (h : 1 < p) (C) (hC : C ∈ altDomain u v) : altScalar u v j w p C ≤ 0 :=
    (hu C hC).trans_eq (hz.resolve_left h.ne')
  have hneg (c) (hc : 1 ≤ c) (hlt : c < p) (C) (hC : C ∈ altDomain u v) :
      altScalar u v j w c C < 0 :=
    (altScalar_strict j hw hs (zero_lt_one.trans_le hc) hlt hC).trans_le
      (hzero (hc.trans_lt hlt) C hC)
  refine ⟨p,Ψ,j,w,hp,hb,hw,hs,?_,fun h => ⟨hzero h,?_⟩⟩
  · intro c hc
    have ha (h : p ≤ c) := altLevel_mono hp0 h hΨ'
    have he (h : p ≤ c) := altScalar_lower j hw hs (ha h)
    have hf : (∃ C ∈ altDomain u v, 0 ≤ altScalar u v j w c C) ↔ p ≤ c := by
      refine ⟨?_,fun h => ⟨_,hΨ'.1,he h⟩⟩
      rintro ⟨C,hC,h⟩
      exact le_of_not_gt fun hlt => (hneg c hc hlt C hC).not_ge h
    refine ⟨⟨fun h => (ht c hc).1.mp ⟨Ψ,h⟩,fun h =>
      (altLevel_channel (hx 0).1 (hy 0).1 u v hc Ψ).mp (ha h)⟩,
      (ht c hc).1,hf,⟨fun h => hf.mp ⟨_,hΨ'.1,h⟩,he⟩,fun h => ?_⟩
    exact (altScalar_lower j hw hs hΨ').trans_lt (altScalar_strict j hw hs hp0 h hΨ'.1)
  · intro i hi Φ hΦ
    have hΦ' := (altLevel_channel (hx 0).1 (hy 0).1 u v hp Φ).mpr hΦ
    have hl := (altValue_threshold_iff (altLine u v p)
      (fun z => altPath_hermitian u v p z.val hΦ'.1) 0).mp hΦ'.2
    have he := saddle_active (f := altValue (altLine u v p)) (q := j)
      hw hs (hzero h) hΦ'.1 hl i hi
    exact (altSphere_active (hΦ'.2 (j i).1) (j i).2 he).trans (zero_smul _ _)

theorem altScalar_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ (j : Fin (altDim u.W v.W) → AltInterval × AltSphere u.W)
      (w : Fin (altDim u.W v.W) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ c : ℝ, 1 ≤ c → ((∃ Ψ, WinMeets u v Ψ c) ↔
        ∃ C ∈ altDomain u v, 0 ≤ ∑ i, w i * altValue (altLine u v c) (j i) C) := by
  obtain ⟨_,_,j,w,_,_,hw,hs,h,_⟩ := altScalar_critical hx hy u v
  exact ⟨j,w,hw,hs,fun c hc => (h c hc).2.1.trans (h c hc).2.2.1.symm⟩

end QuantumCommon
