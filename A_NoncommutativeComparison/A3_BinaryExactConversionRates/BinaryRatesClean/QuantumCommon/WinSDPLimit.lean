import QuantumCommon.WinSDPOutput

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open scoped MatrixOrder
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


omit [DecidableEq I] [DecidableEq G] in
theorem winFits_some (u : WinFace X) (v : WinFace Y) (c : ℝ) :
    ∃ L, 0 ≤ L ∧ WinFits u v c L := by
  let f := fun i => |Real.log ((u.weakPos.1.eigenvalues i)⁻¹)|
  let g := fun j => |Real.log (c⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹)|
  have hf : ∀ i, 0 ≤ f i := fun i => abs_nonneg _
  have hg : ∀ j, 0 ≤ g j := fun j => abs_nonneg _
  refine ⟨(∑ i, f i) + ∑ j, g j,?_,fun i => ?_,fun j => ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun i _ => hf i) (Finset.sum_nonneg fun i _ => hg i)
  · exact (Finset.single_le_sum (f := f) (fun i _ => hf i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hg i))
  · exact (Finset.single_le_sum (f := g) (fun j _ => hg j) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hf i))

theorem winMeets_close (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W)
    (hc : 1 ≤ c) (h : ∀ r : ℝ, 1 < r → WinMeets u v Ψ (c*r*r)) :
    WinMeets u v Ψ c := by
  refine ⟨(h 2 (by norm_num)).1,hc,fun s hl hu hn => ?_⟩
  let A := u.columnᴴ * mpow (X 0) (-s) * u.column
  let B := meanDualApply Ψ (v.columnᴴ * mpow (Y 0) (-s) * v.column)
  let f := fun r : ℝ => c * max 1 r * max 1 r
  let S := {r : ℝ | (s⁻¹ • (A - ((f r)^(-s)) • B)).PosSemidef}
  have hpos (r : ℝ) : 0 < f r := by
    have : 0 < max 1 r := one_pos.trans_le (le_max_left _ _)
    unfold f
    have : 0 < c := by linarith
    positivity
  have hcont : Continuous f := by unfold f; fun_prop
  have hp : Continuous (fun r => (f r)^(-s)) :=
    hcont.rpow_const (fun r => Or.inl (hpos r).ne')
  have hcl : IsClosed S := by
    unfold S
    simp_rw [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_le continuous_const
      ((continuous_const (y := s⁻¹)).smul ((continuous_const (y := A)).sub
        (hp.smul (continuous_const (y := B)))))
  have hi : Set.Ioc (1:ℝ) 2 ⊆ S := by
    intro r hr
    have he : f r = c*r*r := by simp only [f,max_eq_right hr.1.le]
    change (s⁻¹ • (A - ((f r)^(-s)) • B)).PosSemidef
    rw [he]
    exact (h r hr.1).2.2 s hl hu hn
  have ha := hcl.closure_subset_iff.mpr hi
  rw [closure_Ioc (by norm_num : (1:ℝ) ≠ 2)] at ha
  have ht := ha (show (1:ℝ) ∈ Set.Icc (1:ℝ) 2 by constructor <;> norm_num)
  change (s⁻¹ • (A - ((f 1)^(-s)) • B)).PosSemidef at ht
  simpa only [f,max_self,mul_one] using ht

theorem winSDP_same (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) {C : Sq (u.W × v.W)}
    (h : ∀ N : ℕ, 2 ≤ N → WinSDP u v c (winNetNat N) C) :
    ∃ Ψ : CPTPMap u.W v.W, choiOnPairs Ψ.toLinearMap = C ∧ WinMeets u v Ψ c := by
  obtain ⟨Ψ,rfl,he,_⟩ := winSDP_iff.mp (h 2 le_rfl)
  refine ⟨Ψ,rfl,winMeets_close u v Ψ hc (fun r hr => ?_)⟩
  obtain ⟨L,hl,hw⟩ := winFits_some u v c
  have hd := winSize_length hl hr
  refine winPoly_meets hx hy u v hc hr hw hd Ψ he (fun q hq => ?_)
  rw [WinReads,← winDual_eq]
  exact (h _ hd.2.1).2.2.2 q hq

end QuantumCommon
