import QuantumCommon.AltGrow

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


variable {u : WinFace X} {v : WinFace Y} {C : Sq (u.W × v.W)} {r t L p : ℝ}

def AltPart (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset AltInterval) (t : ℝ)
    (C : Sq (u.W × v.W)) : Prop :=
  C ∈ altDomain u v ∧ ∀ s ∈ T, (altLine u v c s C - t • (1 : Sq u.W)).PosSemidef

theorem altPart_raise {T : Finset AltInterval} (hc : 0 < c) (hr : 1 < r) (hw : WinFits u v c L)
    (h : AltPart u v c T t C) : AltPart u v (c*r) T (t + winAllowance L r) C := by
  refine ⟨h.1,fun s hs => ?_⟩
  refine altPath_step (t := s.val) (a := 0) (b := winAllowance L r)
    u v h.1 (h.2 s hs) (by rw [add_zero]) (by simp) ?_
  intro j
  have hh := winShift_down (mul_pos (inv_pos.mpr hc)
    (inv_pos.mpr (v.weakPos.eigenvalues_pos j))) (hw.2 j) hr s.property
  rw [show (c*r)⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹ =
    c⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹ / r by rw [mul_inv,div_eq_mul_inv]; ring]
  exact le_sub_iff_add_le.mp hh

theorem altPart_stronger {T : Finset AltInterval} (hc : 0 < c) (hp : c < p)
    (h : AltPart u v c T t C) : ∃ a, t < a ∧ AltPart u v p T a C := by
  obtain ⟨L,_,hw⟩ := winFits_some u v c
  have hr := (one_lt_div hc).mpr hp
  have he := altPart_raise hc hr hw h
  rw [mul_div_cancel₀ _ hc.ne'] at he
  exact ⟨_,lt_add_of_pos_right _ (mul_pos (Real.log_pos hr) (Real.exp_pos _)),he⟩

theorem altLevel_mono (hc : 0 < c) (hp : c ≤ p) (h : AltLevel u v c t C) :
    AltLevel u v p t C := by
  rcases hp.eq_or_lt with rfl|hlt
  · exact h
  obtain ⟨L,_,hw⟩ := winFits_some u v c
  have hr := (one_lt_div hc).mpr hlt
  have he := altLevel_grow hc hr hw h
  rw [mul_div_cancel₀ _ hc.ne'] at he
  refine ⟨h.1,fun s => ?_⟩
  have hm := altPath_hermitian u v p s.val h.1
  exact (altSphere_psd_sub_iff hm t).mpr fun e =>
    (lt_add_of_pos_right _ (mul_pos (Real.log_pos hr) (Real.exp_pos _))).le.trans
      ((altSphere_psd_sub_iff hm _).mp (he.2 s) e)

theorem altLevel_channel (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) (Ψ : CPTPMap u.W v.W) :
    AltLevel u v c 0 (choiOnPairs Ψ.toLinearMap) ↔ WinMeets u v Ψ c := by
  simp only [AltLevel,zero_smul,sub_zero]
  have hp := zero_lt_one.trans_le hc
  constructor
  · rintro ⟨hC,h⟩
    have he := hC.2.2.1
    rw [linearOfChoi_of_choi] at he
    refine ⟨he,hc,fun s hl hu hs => ?_⟩
    rw [← altPath_eq hx hy u v hp hs]
    exact h ⟨s,hl,hu⟩
  · rintro ⟨ha,_,h⟩
    refine ⟨winSDP_iff.mpr ⟨Ψ,rfl,ha,by simp⟩,altPath_closed u v hp _ ?_⟩
    intro s hl hu hs
    rw [altPath_eq hx hy u v hp hs]
    exact h s hl hu hs

end QuantumCommon
