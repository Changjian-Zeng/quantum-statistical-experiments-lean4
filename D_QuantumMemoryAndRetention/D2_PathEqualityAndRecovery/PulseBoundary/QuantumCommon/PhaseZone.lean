import QuantumCommon.PhaseSpot

noncomputable section
namespace QuantumCommon

theorem phase_top_zone {a c s B β γ L : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hb : 0 < β) (hg : 0 < γ) (hB : 0 ≤ B) (hL : 0 < L) (M : ℝ) :
    ∃ L' M' : ℝ, 0 < L' ∧ 0 < M' ∧
    ∀ {I : Type} {h : I → ℕ} {E F : I → ℝ} {w D A K t u : ℝ} {b : I},
    0 ≤ w → phaseTop c s a β γ B M' L' (h b) (E b) (F b) w K t u D A →
    ∀ i j, energyZone h E β w K t b i → energyZone h F γ w K u b j →
    bandSpot c s a L M w D A (h b) i.val j.val := by
  obtain ⟨L',M',hl,hm,hh⟩ := phase_top_spot hc hs hu ha hb hg hB hL M
  exact ⟨L',M',hl,hm,fun hw htop _ _ hi hj => hh hw htop hi hj⟩

theorem phase_zone_signal {a c s B β γ : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hb : 0 < β) (hg : 0 < γ) (hB : 0 ≤ B) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
    ∀ {I : Type} {h : I → ℕ} {E F : I → ℝ} {w D A K t u : ℝ} {b : I},
    0 ≤ w → phaseTop c s a β γ B M L (h b) (E b) (F b) w K t u D A →
    ∀ i j, energyZone h E β w K t b i → energyZone h F γ w K u b j →
    4*D*A ≤ w * spinEntry c s (h b) i.val j.val := by
  obtain ⟨L,M,hl,_,hspot⟩ := band_spot hc hs hu ha
  obtain ⟨L',M',hl',hm',hzone⟩ := phase_top_zone hc hs hu ha hb hg hB hl M
  exact ⟨L',M',hl',hm',fun hw htop i j hi hj => hspot hw (hzone hw htop i j hi hj)⟩

end QuantumCommon
