import QuantumCommon.WinLimit
import QuantumCommon.WinLimitAsymptotic
import QuantumCommon.WinLimitPoly

/-! Strict support inclusion supplies both open-endpoint conditions.
A polynomial envelope and a genuine upper limit give a fixed finite choice. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
set_option maxHeartbeats 1300000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem winLimit_miss {X Z : Sq I} (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (h : LinearMap.range Z.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    0 < binMiss X Z := by
  refine (binMiss_data (Z := Z) hx).2.2.2.1.lt_of_ne fun heq => ?_
  have ht : (binFlagProj Z * X).trace = 0 := by
    rw [(binFlagProj_effect Z).trace_real hx]
    change (binMiss X Z : ℂ) = 0
    rw [← heq,Complex.ofReal_zero]
  have hp := (positive_trace_product (binFlagProj_effect Z).1 hx.1).2.mp ht
  have hm : binFlagProj Z * Z = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨v,hv⟩ := h (show Z *ᵥ Pi.single i 1 ∈ LinearMap.range Z.mulVecLin from ⟨_,rfl⟩)
    change X *ᵥ v = Z *ᵥ Pi.single i 1 at hv
    rw [← Matrix.mulVec_mulVec,← hv,Matrix.mulVec_mulVec,hp,Matrix.zero_mulVec,Matrix.zero_mulVec]
  rw [binFlagProj_fix] at hm
  have he := hz.2
  rw [hm,trace_zero] at he
  exact zero_ne_one he

theorem winLimit_strict {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r d : ℝ}
    {a b k : ℕ} {C e : ℕ → ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (C L) / L))
    (hc : limsup (fun L : ℕ => Real.log (C L) / L) atTop <
      (-Real.log (binFailure X)) * (b/r-a))
    (he : ∀ᶠ L : ℕ in atTop, 0 < e L ∧ e L ≤ d * ((L:ℝ)+1)^k)
    (h : ∃ᶠ L : ℕ in atTop, ∃ c : ℝ, c ≤ 16*C L*e L ∧
      ∃ K, Nonempty (BinWitness X Y (a*L) (b*L) K c)) :
    EventuallyFloor (plainBlocks X Y) r :=
  winLimit_rate hx hy (winLimit_miss (hx 0) (hx 1) hs.le) (binMiss_lt (hx 0) hs.not_ge)
    ha hr (winLimit_limsup hb hc) (winLimit_poly he) h

end QuantumCommon
