import QuantumCommon.AltWidth

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


open Real

def AltApprox (u : WinFace X) (v : WinFace Y) (N k : ℕ) : Prop :=
  ∃ S : Finset ℚ, S ⊆ winNetNat N ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W ∧
    altCut u v S = altCut u v (winNetNat N) ∧
    altCut u v S ≤ altOpt u v ∧ altOpt u v ≤ altCut u v S * exp (1/(k:ℝ)) ∧
    ∃ Ψ : CPTPMap u.W v.W,
      (∀ c : ℝ, 1 ≤ c →
        ((∃ D, WinSDP u v c S D) ↔ altCut u v S ≤ c) ∧
        ((∃ D, WinSDP u v c (winNetNat N) D) ↔ altCut u v S ≤ c) ∧
        (WinSDP u v c (winNetNat N) (choiOnPairs Ψ.toLinearMap) ↔ altCut u v S ≤ c)) ∧
      WinMeets u v Ψ (altCut u v S * exp (1/(k:ℝ)))

theorem altApprox_of_width (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {N k : ℕ} (hk : 0 < k)
    {W : ℝ} (hw : ∀ c, 1 ≤ c → c ≤ altOpt u v → WinFits u v c W)
    (hN : WinSize W (exp (1/(2*(k:ℝ)))) N) : AltApprox u v N k := by
  have hg := winNetNat_good hN.2.1
  obtain ⟨S,hst,hs,hsd,he,C,hC⟩ := altGrid_basis hx hy u v (altNet_nonempty hN.2.1) hg
  obtain ⟨hl,hu⟩ := altCut_lower hx hy u v hg
  obtain ⟨Ψ,rfl,ha,hq⟩ := winSDP_iff.mp ((hC _ hl).2.2.mpr le_rfl)
  have hr : 1 < exp (1/(2*(k:ℝ))) := one_lt_exp_iff.mpr (by positivity)
  have h := winPoly_meets (hx 0).1 (hy 0).1 u v hl hr (hw _ hl hu) hN Ψ ha hq
  rw [mul_assoc,← exp_add,show (1:ℝ)/(2*(k:ℝ))+1/(2*(k:ℝ))=1/k by ring] at h
  refine ⟨S,hst,hs,hsd,he,?_⟩
  rw [he]
  exact ⟨hu,((altOpt_spec hx hy u v).2.2 _ h.2.1).mp ⟨Ψ,h⟩,Ψ,hC,h⟩

/-- A common mesh for all block lengths and all choices of support frames.
    The subgrid and the channel may depend on the frames, but not on the
    queried scale. -/
theorem altApprox_uniform (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ M : ℕ, ∀ l k : ℕ, 0 < k → ∃ N : ℕ, 2 ≤ N ∧ (winNetNat N).card ≤ M*(l+1)^2*k ∧
      ∀ n m : ℕ, n ≤ l → m ≤ l →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
        (v : WinFace (fun i => tensorPowerMat (Y i) m)), AltApprox u v N k := by
  obtain ⟨L,hl,hw⟩ := altWidth hx hy
  obtain ⟨M,hM⟩ := altResolution hl
  refine ⟨M,fun l k hk => ?_⟩
  obtain ⟨N,hn,hN,h⟩ := hM l k hk
  refine ⟨N,hn,hN,fun n m h₁ h₂ u v => ?_⟩
  obtain ⟨W,hW,hu,hf⟩ := hw l n m h₁ h₂ u v
  exact altApprox_of_width (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) u v hk hf (h W hW hu)

end QuantumCommon
