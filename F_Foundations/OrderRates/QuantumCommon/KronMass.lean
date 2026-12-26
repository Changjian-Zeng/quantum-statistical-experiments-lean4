import QuantumCommon.ParallelUpper

/-! Tensoring two common positive substates preserves joint feasibility.
The lower bound uses the supremum and does not need attainment. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder Kronecker
variable {I κ : Type} [Fintype I] [Fintype κ]
  {A B : Sq I} {K L : Sq κ} {a c : ℝ}

omit [Fintype I] [Fintype κ] in
private theorem kron_sub_psd {Z : Sq I} {W : Sq κ}
    (ha : A.PosSemidef) (hw : W.PosSemidef)
    (haz : (A-Z).PosSemidef) (hkw : (K-W).PosSemidef) :
    (A ⊗ₖ K - Z ⊗ₖ W).PosSemidef := by
  have he : A ⊗ₖ K - Z ⊗ₖ W = A ⊗ₖ (K-W) + (A-Z) ⊗ₖ W := by
    ext ⟨i,j⟩ ⟨u,v⟩
    change A i u * K j v - Z i u * W j v =
      A i u * (K j v - W j v) + (A i u - Z i u) * W j v
    ring
  rw [he]
  exact (ha.kronecker hkw).add (haz.kronecker hw)

theorem common_kron_mem (h : a ∈ commonTraces A B) (hκ : c ∈ commonTraces K L) :
    a*c ∈ commonTraces (A ⊗ₖ K) (B ⊗ₖ L) := by
  obtain ⟨Z,hz,h₁,h₂,rfl⟩ := h
  obtain ⟨W,hw,h₃,h₄,rfl⟩ := hκ
  have ha : A.PosSemidef := by simpa only [sub_add_cancel] using h₁.add hz
  have hb : B.PosSemidef := by simpa only [sub_add_cancel] using h₂.add hz
  refine ⟨Z ⊗ₖ W, hz.kronecker hw, kron_sub_psd ha hw h₁ h₃, kron_sub_psd hb hw h₂ h₄, ?_⟩
  have he : (Z.trace.re : ℂ) = Z.trace := Complex.ext rfl (Complex.nonneg_iff.mp hz.trace_nonneg).2
  rw [trace_kronecker, ← he, Complex.ofReal_re, Complex.re_ofReal_mul]

private theorem common_bdd_kron (A B : Sq I) : BddAbove (commonTraces A B) := by
  refine ⟨A.trace.re, ?_⟩
  rintro _ ⟨Z,_,h₀,_,rfl⟩
  have h := (Complex.nonneg_iff.mp h₀.trace_nonneg).1
  rwa [trace_sub, Complex.sub_re, sub_nonneg] at h

private theorem zero_common_kron (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (0:ℝ) ∈ commonTraces A B :=
  ⟨0, PosSemidef.zero, by rwa [sub_zero], by rwa [sub_zero], by simp⟩

theorem common_kron_lower (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : 0 < c) (hκ : c ∈ commonTraces K L) :
    sSup (commonTraces A B) * c ≤ sSup (commonTraces (A ⊗ₖ K) (B ⊗ₖ L)) := by
  apply (le_div_iff₀ hc).mp
  apply csSup_le ⟨0, zero_common_kron ha hb⟩
  intro s h
  exact (le_div_iff₀ hc).mpr (le_csSup (common_bdd_kron _ _) (common_kron_mem h hκ))

theorem common_kron_product (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef) :
    sSup (commonTraces A B) * sSup (commonTraces K L) ≤
      sSup (commonTraces (A ⊗ₖ K) (B ⊗ₖ L)) := by
  have ht : 0 ≤ sSup (commonTraces (A ⊗ₖ K) (B ⊗ₖ L)) :=
    le_csSup (common_bdd_kron _ _) (zero_common_kron (ha.kronecker hk) (hb.kronecker hl))
  have hu := le_csSup (common_bdd_kron _ _) (zero_common_kron ha hb)
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact ht
  rw [mul_comm]
  apply (le_div_iff₀ h).mp
  apply csSup_le ⟨0, zero_common_kron hk hl⟩
  intro s hs
  apply (le_div_iff₀ h).mpr
  rw [mul_comm]
  by_cases hp : 0 < s
  · exact common_kron_lower ha hb hp hs
  · exact (mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_gt hp)).trans ht

theorem positive_common_trace [Nonempty κ] (hk : K.PosDef) (hl : L.PosDef) :
    ∃ c : ℝ, 0 < c ∧ c ∈ commonTraces K L := by
  classical
  obtain ⟨hw,h₁,h₂⟩ := parallel_common hk hl
  have hp : 0 < ((K⁻¹+L⁻¹)⁻¹).trace.re :=
    (Complex.pos_iff.mp (hk.inv.add hl.inv).inv.trace_pos).1
  exact ⟨_, hp, _, hw, h₁, h₂, rfl⟩

theorem common_kron_posdef [Nonempty κ] (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosDef) (hl : L.PosDef) :
    ∃ c : ℝ, 0 < c ∧ c ∈ commonTraces K L ∧
      sSup (commonTraces A B) * c ≤ sSup (commonTraces (A ⊗ₖ K) (B ⊗ₖ L)) := by
  obtain ⟨c,hc,hκ⟩ := positive_common_trace hk hl
  exact ⟨c,hc,hκ,common_kron_lower ha hb hc hκ⟩

end QuantumCommon
