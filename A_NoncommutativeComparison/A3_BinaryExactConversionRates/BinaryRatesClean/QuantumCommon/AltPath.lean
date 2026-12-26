import QuantumCommon.AltCurve

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


theorem altPath_hermitian (u : WinFace X) (v : WinFace Y) (c s : ℝ)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) : (altPath u v c s C).IsHermitian := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  rw [altPath,winDual_eq]
  apply (altCurve_hermitian _ _ _).sub
  simp only [IsHermitian,meanDualApply,conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose,(altCurve_hermitian _ _ _).eq,Matrix.mul_assoc]

theorem altPath_eq (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 0 < c) {s : ℝ} (hs : s ≠ 0)
    (Ψ : CPTPMap u.W v.W) :
    altPath u v c s (choiOnPairs Ψ.toLinearMap) =
    s⁻¹ • (u.columnᴴ * mpow (X 0) (-s) * u.column -
      (c^(-s)) • meanDualApply Ψ (v.columnᴴ * mpow (Y 0) (-s) * v.column)) := by
  have e (A : Sq v.W) (a b : ℝ) :
      meanDualApply Ψ (a • (1 : Sq v.W) + b • A) =
        a • (1 : Sq u.W) + b • meanDualApply Ψ A := by
    simp only [meanDualApply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Finset.sum_add_distrib,← Finset.smul_sum,Ψ.trace_preserving]
  rw [altPath,winDual_eq,altCurve_eq u one_pos hs,altCurve_eq v (inv_pos.mpr hc) hs,e,
    add_sub_add_left_eq_sub,Real.one_rpow,mul_one,Real.inv_rpow hc.le,← Real.rpow_neg hc.le,
    mul_smul,← smul_sub,winFace_read u hx,winFace_read v hy]

abbrev AltInterval := Set.Icc (-1:ℝ) 1

def altLine (u : WinFace X) (v : WinFace Y) (c : ℝ) (s : AltInterval) :=
  altPath u v c s.val

open scoped MatrixOrder in
omit [DecidableEq I] [DecidableEq G] in
theorem altPath_closed (u : WinFace X) (v : WinFace Y) (hc : 0 < c)
    (C : Sq (u.W × v.W))
    (h : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → s ≠ 0 → (altPath u v c s C).PosSemidef) :
    ∀ s : AltInterval, (altLine u v c s C).PosSemidef := by
  rintro ⟨s,hl,hu⟩
  by_cases hs : s = 0
  · subst s
    let A := {s : ℝ | (altPath u v c s C).PosSemidef}
    have hh : IsClosed A := by
      unfold A
      simp_rw [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_le continuous_const (altPath_continuous u v hc C)
    have hi : Set.Ioc (0:ℝ) 1 ⊆ A := fun w hw => h w (by linarith [hw.1]) hw.2 hw.1.ne'
    have ht := hh.closure_subset_iff.mpr hi
    rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)] at ht
    exact ht (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,by norm_num⟩)
  · exact h s hl hu hs

theorem altPath_iff (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) :
    (∃ Ψ, WinMeets u v Ψ c) ↔
      ∃ C ∈ altDomain u v, ∀ s : AltInterval, (altLine u v c s C).PosSemidef := by
  have hc' := zero_lt_one.trans_le hc
  constructor
  · rintro ⟨Ψ,ha,_,h⟩
    refine ⟨_,winSDP_iff.mpr ⟨Ψ,rfl,ha,by simp⟩,altPath_closed u v hc' _ ?_⟩
    intro s hl hu hs
    rw [altPath_eq hx hy u v hc' hs]
    exact h s hl hu hs
  · rintro ⟨C,hC,h⟩
    obtain ⟨Ψ,rfl,ha,_⟩ := winSDP_iff.mp hC
    refine ⟨Ψ,ha,hc,fun s hl hu hs => ?_⟩
    rw [← altPath_eq hx hy u v hc' hs]
    exact h ⟨s,hl,hu⟩

end QuantumCommon
