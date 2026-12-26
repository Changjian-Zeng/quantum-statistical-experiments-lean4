import QuantumCommon.AltBasis

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


variable {u : WinFace X} {v : WinFace Y} {L r : ℝ} {N : ℕ}

def altOpt (u : WinFace X) (v : WinFace Y) :=
  sInf {c : ℝ | 1 ≤ c ∧ ∃ Ψ, WinMeets u v Ψ c}

theorem altOpt_spec (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    1 ≤ altOpt u v ∧ altOpt u v ≤ altScale u v ∧
      ∀ c : ℝ, 1 ≤ c → ((∃ Ψ, WinMeets u v Ψ c) ↔ altOpt u v ≤ c) := by
  obtain ⟨p,hp,hu,_,h⟩ := altScale_threshold hx hy u v
  have hm : IsLeast {c : ℝ | 1 ≤ c ∧ ∃ Ψ, WinMeets u v Ψ c} p :=
    ⟨⟨hp,(h p hp).1.mpr le_rfl⟩,fun c he => (h c he.1).1.mp he.2⟩
  rw [altOpt,hm.csInf_eq]
  exact ⟨hp,hu,fun c hc => (h c hc).1⟩

theorem altCut_lower (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hT : ∀ q ∈ T, WinLabel q) :
    1 ≤ altCut u v T ∧ altCut u v T ≤ altOpt u v := by
  obtain ⟨hp,_,ht⟩ := altOpt_spec hx hy u v
  obtain ⟨Ψ,hΨ⟩ := (ht _ hp).mpr le_rfl
  obtain ⟨he,_,hg⟩ := altCut_spec hx hy u v hT
  exact ⟨he,(hg _ hp).2.mp ⟨_,altGrid_from hT hΨ⟩⟩

theorem altCut_recover (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hr : 1 < r)
    (hN : 2 ≤ N)
    (h : ∀ c : ℝ, 1 ≤ c → c ≤ altOpt u v →
      ∀ C, WinSDP u v c (winNetNat N) C → ∃ Ψ, WinMeets u v Ψ (c*r*r)) :
    altOpt u v ≤ altCut u v (winNetNat N) * r * r := by
  obtain ⟨hl,hu⟩ := altCut_lower hx hy u v (winNetNat_good hN)
  obtain ⟨_,C,hC⟩ := altCut_spec hx hy u v (winNetNat_good hN)
  refine ((altOpt_spec hx hy u v).2.2 _
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl hr.le) hr.le)).mp ?_
  exact h _ hl hu C ((hC _ hl).1.mpr le_rfl)

omit [DecidableEq I] [DecidableEq G] in
theorem altFits_range (hw : WinFits u v 1 L) (hc : 1 ≤ c) (h : c ≤ altScale u v) :
    WinFits u v c (L + Real.log (altScale u v)) := by
  have hp := zero_lt_one.trans_le hc
  have hi := Real.log_nonneg hc
  have hl := Real.log_le_log hp h
  refine ⟨fun i => by linarith [hw.1 i],fun j => ?_⟩
  have he := hw.2 j
  rw [inv_one,one_mul] at he
  rw [Real.log_mul (inv_pos.mpr hp).ne' (inv_pos.mpr (v.weakPos.eigenvalues_pos j)).ne',
    Real.log_inv,abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem altCut_bound (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hr : 1 < r)
    (hw : WinFits u v 1 L) (hN : WinSize (L + Real.log (altScale u v)) r N) :
    altCut u v (winNetNat N) ≤ altOpt u v ∧
    altOpt u v ≤ altCut u v (winNetNat N) * r * r := by
  refine ⟨(altCut_lower hx hy u v (winNetNat_good hN.2.1)).2,
    altCut_recover hx hy u v hr hN.2.1 ?_⟩
  intro d hd h C hC
  obtain ⟨Ψ,_,he,hq⟩ := winSDP_iff.mp hC
  have hfit := altFits_range hw hd (h.trans (altOpt_spec hx hy u v).2.1)
  exact ⟨Ψ,winPoly_meets (hx 0).1 (hy 0).1 u v hd hr hfit hN Ψ he hq⟩

end QuantumCommon
