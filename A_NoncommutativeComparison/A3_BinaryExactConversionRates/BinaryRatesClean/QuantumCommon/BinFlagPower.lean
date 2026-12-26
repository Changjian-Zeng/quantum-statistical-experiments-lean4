import QuantumCommon.BinFlagGap
import QuantumCommon.BinFlagOrder
import QuantumCommon.BinStartPower

/-! Exact arbitrary block costs for the qubit pair. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

theorem binFlag_power_threshold {G : Type} [Fintype G] [DecidableEq G]
    {C : Sq G} {u : G → ℂ} {r : ℝ}
    (hc : C.PosDef) (hu : star u ⬝ᵥ u = 1)
    (bound : ∀ a : ℝ, (C - (a:ℂ) • vecProj u).PosSemidef ↔ a ≤ r)
    (m : ℕ) (a : ℝ) :
    (tensorPowerMat C m - (a:ℂ) • tensorPowerMat (vecProj u) m).PosSemidef ↔ a ≤ r^m := by
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hc.isUnit u
  have hn : v ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at hv
    simp [← hv] at hu
  let d := (star v ⬝ᵥ u).re
  have hd : 0 < d := by
    unfold d
    rw [← hv]
    exact hc.re_dotProduct_pos hn
  have he : star v ⬝ᵥ u = (d:ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, ← hv]
      exact herm_quad_im_zero hc.1 v
  have h (x : ℝ) := binStart_rankOne hc.posSemidef hv hd he x
  have hr : r = 1/d := le_antisymm ((h r).mp ((bound r).mpr le_rfl))
    ((bound _).mp ((h _).mpr le_rfl))
  rw [hr]
  exact binStart_power hc.posSemidef hv hd he m a

theorem binFlagQubit_classical_power (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/2) (p m : ℕ) :
    (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![binFlagQubit (t/2),binFlagPlus] i) p)
        (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i))
        (fun i => tensorPowerMat (![binFlagQubit t,binFlagPlus] i) m)) ↔
    (1/2:ℝ)^p ≤ (2*t*(1-t))^m := by
  have hx := binFlagQubit_valid (t := t/2) (by positivity) (by linarith)
  have hy := binFlagQubit_valid ht (by linarith)
  refine (binStart_general_power p m hx binFlagPlus_state hy (binAnchor_unit 1)).trans ?_
  rw [binFlagQubit_miss]
  exact binFlag_power_threshold (binFlagQubit_state ht (by linarith)).1
    (binAnchor_unit 1) (binFlagQubit_rank ht (by linarith)) m _

theorem binFlagQubit_direct_power (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/2) (p m : ℕ) :
    plainBlocks ![binFlagQubit (t/2),binFlagPlus] ![binFlagQubit t,binFlagPlus] p m ↔
    m ≤ p := by
  let X := ![binFlagQubit (t/2),binFlagPlus]
  have hx := binFlagQubit_valid (t := t/2) (by positivity) (by linarith)
  have hy := binFlagQubit_valid ht (by linarith)
  constructor
  · rintro ⟨T,hT⟩
    have h₀ : T.apply (tensorPowerMat (binFlagQubit (t/2)) p) =
        tensorPowerMat (binFlagQubit t) m := hT 0
    have h₁ : T.apply (tensorPowerMat binFlagPlus p) = tensorPowerMat binFlagPlus m := hT 1
    have h := binMiss_mono (tensorPowerMat_isQuantumState hx p)
      (tensorPowerMat_isQuantumState binFlagPlus_state p) T h₀ h₁
    rw [binMiss_word hx, binMiss_word hy, binFlagQubit_miss, binFlagQubit_miss] at h
    by_contra! hl
    have hs : (1/2:ℝ)^m ≤ (1/2:ℝ)^(p+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at hs
    linarith only [h,hs,show 0 < (1/2:ℝ)^p by positivity]
  · intro h
    have htr : ∀ i, (X i).trace = 1 := by
      intro i
      fin_cases i
      · exact hx.2
      · exact binFlagPlus_state.2
    exact exact_trans (discard_power X htr h) (exact_power (binFlagQubit_direct ht hu) m)

end QuantumCommon
