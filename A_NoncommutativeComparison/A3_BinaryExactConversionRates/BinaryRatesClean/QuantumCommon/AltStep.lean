import QuantumCommon.AltBest

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


variable {s t a b d e : ℝ}

omit [DecidableEq I] in
theorem altCurve_order (u : WinFace X)
    (h : ∀ i, a + winSlope (d * (u.weakPos.1.eigenvalues i)⁻¹) t ≤
      winSlope (e * (u.weakPos.1.eigenvalues i)⁻¹) s) :
    (altCurve u e s - (a • (1 : Sq u.W) + altCurve u d t)).PosSemidef := by
  have hp := binEval_mono (binEffects_psd ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J))
    (f := fun i => a + 1 * winSlope (d * (u.weakPos.1.eigenvalues i)⁻¹) t)
    (g := fun i => winSlope (e * (u.weakPos.1.eigenvalues i)⁻¹) s)
    (by simpa only [one_mul] using h)
  rw [binEval_affine,winGram u.weakPos u.hj,one_smul] at hp
  exact hp

theorem altDual_order (u : WinFace X) (v : WinFace Y)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) {A B : Sq v.W}
    (hp : (A - (b • (1 : Sq v.W) + B)).PosSemidef) :
    (winDual C A - (b • (1 : Sq u.W) + winDual C B)).PosSemidef := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  rw [winDual_eq,winDual_eq]
  have hh : (meanDualApply Ψ (A - (b • (1 : Sq v.W) + B))).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => hp.conjTranspose_mul_mul_same (Ψ.kraus i)
  simpa only [meanDualApply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.smul_sum,Ψ.trace_preserving] using hh

theorem altPath_step (u : WinFace X) (v : WinFace Y)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v)
    {c' r k : ℝ}
    (hp : (altPath u v c t C - r • (1 : Sq u.W)).PosSemidef)
    (h : k ≤ r + a + b)
    (hl : ∀ i, a + winSlope ((u.weakPos.1.eigenvalues i)⁻¹) t ≤
      winSlope ((u.weakPos.1.eigenvalues i)⁻¹) s)
    (hr : ∀ j, b + winSlope (c'⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹) s ≤
      winSlope (c⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹) t) :
    (altPath u v c' s C - k • (1 : Sq u.W)).PosSemidef := by
  have h₁ := altCurve_order (e := 1) (d := 1) (a := a) (s := s) (t := t) u
    (by simpa only [one_mul] using hl)
  have h₂ := altDual_order u v hC (altCurve_order v hr)
  have h₃ := (Matrix.PosSemidef.one (n := u.W) (R := ℂ)).smul (sub_nonneg.mpr h)
  have hh := ((hp.add h₁).add h₂).add h₃
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) hh
  unfold altPath
  module

end QuantumCommon
