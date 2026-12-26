import QuantumCommon.AltHellyScalarCritical

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem altValue_strict {u : WinFace X} {v : WinFace Y} {c p : ℝ}
    (hc : 0 < c) (hp : c < p) {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v)
    (j : AltInterval × AltSphere u.W) :
    altValue (altLine u v c) j C < altValue (altLine u v p) j C := by
  obtain ⟨L,_,hf⟩ := winFits_some u v c
  have hr := (one_lt_div hc).mpr hp
  have he := altValue_raise hc hr hf hC j
  rw [mul_div_cancel₀ _ hc.ne'] at he
  exact (lt_add_of_pos_right _ (mul_pos (Real.log_pos hr) (Real.exp_pos _))).trans_le he

/-- One direction suffices when evaluated on any channel already feasible
    at the critical scale. This does not assert sufficiency for an arbitrary
    channel chosen after the direction is known. -/
theorem altScalar_direction (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ (p : ℝ) (a : AltInterval × AltSphere u.W),
      1 ≤ p ∧ p ≤ altScale u v ∧ (∃ Ψ, WinMeets u v Ψ p) ∧
      ∀ Φ, WinMeets u v Φ p →
        (1 < p → altLine u v p a.1 (choiOnPairs Φ.toLinearMap) *ᵥ a.2.val = 0) ∧
        ∀ c : ℝ, 1 ≤ c →
          let g := altValue (altLine u v c) a (choiOnPairs Φ.toLinearMap)
          (WinMeets u v Φ c ↔ p ≤ c) ∧
          ((∃ Ψ, WinMeets u v Ψ c) ↔ 0 ≤ g) ∧
          (0 ≤ g ↔ p ≤ c) ∧ (p < c → 0 < g) := by
  obtain ⟨p,Ψ,j,w,hp,hb,hw,hs,hh,hz⟩ := altScalar_critical hx hy u v
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have he (i) := le_antisymm (h i) (hw i)
    simp [he] at hs
  refine ⟨p,j i,hp,hb,⟨Ψ,(hh p hp).1.mpr le_rfl⟩,fun Φ hΦ => ?_⟩
  have hz' (h : 1 < p) := (hz h).2 i hi Φ hΦ
  have hp0 := zero_lt_one.trans_le hp
  have hΦ' := (altLevel_channel (hx 0).1 (hy 0).1 u v hp Φ).mpr hΦ
  have h₀ := (altValue_threshold_iff (altLine u v p)
    (fun z => altPath_hermitian u v p z.val hΦ'.1) 0).mp hΦ'.2 (j i)
  refine ⟨hz',fun c hc => ?_⟩
  have hg : 0 ≤ altValue (altLine u v c) (j i) (choiOnPairs Φ.toLinearMap) ↔ p ≤ c := by
    constructor
    · intro h
      by_contra! hlt
      have he := altValue_strict (zero_lt_one.trans_le hc) hlt hΦ'.1 (j i)
      have h₁ := hz' (hc.trans_lt hlt)
      have h₂ := h.trans_lt he
      simp only [altValue,h₁,dotProduct_zero,Complex.zero_re,lt_self_iff_false] at h₂
    · intro h
      rcases h.eq_or_lt with rfl | hlt
      · exact h₀
      exact h₀.trans (altValue_strict hp0 hlt hΦ'.1 (j i)).le
  exact ⟨⟨fun h => (hh c hc).2.1.mp ⟨_,h⟩,
    fun h => (altLevel_channel (hx 0).1 (hy 0).1 u v hc Φ).mp (altLevel_mono hp0 h hΦ')⟩,
    (hh c hc).2.1.trans hg.symm, hg, fun h => h₀.trans_lt (altValue_strict hp0 h hΦ'.1 (j i))⟩

end QuantumCommon
