import QuantumCommon.HarmonicGap
import QuantumCommon.RootOrder

/-! Common substate masses at the source and target, before and independently
of any conversion or use of an auxiliary state. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem maximalMass_le_mean {I : Type} [Fintype I] [DecidableEq I]
    {A B C : Sq I} (ha : A.PosDef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (he : C * A⁻¹ * C = B) (n : ℕ) :
    maximalMass A B n ≤ C.trace.re ^ n := by
  have hz : (0:ℝ) ∈ commonTraces (tpow A n) (tpow B n) :=
    ⟨0, PosSemidef.zero, by rw [sub_zero]; exact tpow_psd ha.posSemidef n,
      by rw [sub_zero]; exact tpow_psd hb n, by simp⟩
  apply csSup_le ⟨0,hz⟩
  rintro _ ⟨Z,hz,h₁,h₂,rfl⟩
  have hu := (Complex.nonneg_iff.mp (common_bound (tpow_pd ha n)
    (tpow_psd hc n) (tpow_mean ha he n) hz h₁ h₂).trace_nonneg).1
  rwa [trace_sub,Complex.sub_re,sub_nonneg,tpow_trace_re hc] at hu

theorem maximalMass_bounds {p q b : ℝ} (h : MassLaw p q b) :
    (∀ n : ℕ, p^n / b ≤ maximalMass leftR leftS n) ∧
    (∀ n : ℕ, maximalMass rightR rightS n ≤ q^n) := by
  constructor
  · intro n
    obtain ⟨L,hl,h₁,h₂,ht⟩ := h.source n
    have hmem : L.trace.re ∈ commonTraces (tpow leftR n) (tpow leftS n) :=
      ⟨L,hl,h₁,h₂,rfl⟩
    refine ht.trans (le_csSup ?_ hmem)
    refine ⟨(tpow leftR n).trace.re, ?_⟩
    rintro _ ⟨Z,_,hz,_,rfl⟩
    have hu := (Complex.nonneg_iff.mp hz.trace_nonneg).1
    rwa [trace_sub,Complex.sub_re,sub_nonneg] at hu
  · intro n
    exact (maximalMass_le_mean rightR_valid.1 rightS_valid.1.posSemidef
      rightC_psd rightC_mean n).trans
      (pow_le_pow_left₀ (Complex.nonneg_iff.mp rightC_psd.trace_nonneg).1 h.target n)

end QuantumCommon
