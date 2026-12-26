import QuantumCommon.AltQuad
import QuantumCommon.AltHellyDomain

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- A grid element together with one complex probe. -/
abbrev AltTest (I : Type) (T : Finset ℚ) := T × (I → ℂ)

def altRead (u : WinFace X) (v : WinFace Y) (c : ℝ) {T : Finset ℚ}
    (j : AltTest u.W T) := altQuad u v c j.1.val j.2

theorem altRead_iff (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) (C : Sq (u.W × v.W)) :
    WinSDP u v c T C ↔ C ∈ altDomain u v ∧ ∀ j : AltTest u.W T, 0 ≤ altRead u v c j C := by
  constructor
  · intro h
    have he : WinSDP u v c ∅ C := ⟨h.1,h.2.1,h.2.2.1,by simp⟩
    exact ⟨(altDomain_iff u v C c).mpr he,fun j =>
      (altMatrix_psd_iff hx hy he _).mp (h.2.2.2 j.1 j.1.property) j.2⟩
  · rintro ⟨h,he⟩
    exact ⟨h.1,h.2.1,h.2.2.1,fun q hq =>
      (altMatrix_psd_iff hx hy ((altDomain_iff u v C c).mp h) q).mpr (fun x => he (⟨q,hq⟩,x))⟩

theorem altRead_sparse (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) :
    (∀ C, ¬ WinSDP u v c T C) ↔
    ∃ S : Finset (AltTest u.W T), S.card ≤ altDim u.W v.W ∧
      ∃ w : AltTest u.W T → ℝ, (∀ j, 0 ≤ w j) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ C ∈ altDomain u v, (∑ j ∈ S, w j * altRead u v c j C) ≤ -ε := by
  constructor
  · intro h
    apply altDomain_bounded_separation u v
    · exact fun j => altQuad_continuous u v c _ _
    · exact fun j => altQuad_affine u v c _ _
    · rintro ⟨C,hC⟩
      exact h C ((altRead_iff hx hy u v c T C).mpr hC)
  · rintro ⟨S,_,w,hw,ε,hε,h⟩ C hC
    obtain ⟨hD,hq⟩ := (altRead_iff hx hy u v c T C).mp hC
    exact (not_le_of_gt (neg_neg_of_pos hε))
      ((Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hq i)).trans (h C hD))

theorem altRead_global (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) :
    (¬ ∃ Ψ, WinMeets u v Ψ c) ↔
    ∃ N : ℕ, 2 ≤ N ∧
    ∃ S : Finset (AltTest u.W (winNetNat N)), S.card ≤ altDim u.W v.W ∧
      ∃ w : AltTest u.W (winNetNat N) → ℝ, (∀ j, 0 ≤ w j) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ C ∈ altDomain u v, (∑ j ∈ S, w j * altRead u v c j C) ≤ -ε := by
  simp only [winSDP_obstruction hx hy u v hc,altRead_sparse hx hy u v c]

end QuantumCommon
