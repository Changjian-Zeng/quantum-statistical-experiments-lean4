import QuantumCommon.RepairBlock
import QuantumCommon.FlagSupport
import QuantumCommon.CalibBound
import QuantumCommon.BinaryPTP

noncomputable section
namespace ArcRates
open Matrix QuantumCommon BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ : Sq G}

theorem strict_threshold {c d p : ℝ} (hp : 0 < p) (hc : 1 < c) (hd : 0 ≤ d) (m : ℕ)
    (b : d ≤ p / (p + m*(c-1))) :
    1 - (1-d)*p ≤ (1-repairDelta c d)^m := by
  have du := (repairDelta_range c d hc hd).2
  have s : 0 ≤ d*(c-1) := mul_nonneg hd (sub_nonneg.mpr hc.le)
  have le : repairDelta c d ≤ d*(c-1) := div_le_self s (by linarith)
  have w := (le_div_iff₀ (show 0 < p + (m:ℝ)*(c-1) by have : 0 < c-1 := sub_pos.mpr hc; positivity)).mp b
  have k := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) m)
  rw [sub_eq_add_neg 1 (repairDelta c d)]
  exact le_trans (by linarith only [w,k]) (one_add_mul_le_pow (by linarith) m)

theorem strict_window_exists (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (lt : LinearMap.range σ.mulVecLin < LinearMap.range ρ.mulVecLin) :
    ∃ p c : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 < c ∧ ∀ (m : ℕ) (d : ℝ),
      0 ≤ d → d ≤ p / (p + m*(c-1)) →
      plainBlocks ![repairPerturb ρ σ d,σ] ![ρ,σ] (m+1) m := by
  obtain ⟨x,hx,h⟩ := calib_dominated hs.1 hr.1 lt.le
  have bound : LoewnerLE σ (((2+x:ℝ):ℂ) • ρ) := by
    rw [Complex.ofReal_add,add_smul]
    change (((2:ℝ):ℂ) • ρ + (x:ℂ) • ρ - σ).PosSemidef
    rw [add_sub_assoc]
    exact (hr.1.smul (by norm_num : (0:ℂ) ≤ ((2:ℝ):ℂ))).add (Matrix.le_iff.mp h)
  obtain ⟨E,p,he,ec,a,r,hp,u⟩ := flag_effect_exists ρ σ hr hs lt.not_ge
  have c : 1 < 2+x := by linarith
  refine ⟨p,2+x,hp,u,c,fun m d hd b => ?_⟩
  have y := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr c.le)
  have d1 := b.trans ((div_le_one (by linarith)).mpr (by linarith))
  exact flagged_block ρ σ E _ _ _ m hr hs c bound he ec a r hp u hd d1
    (strict_threshold hp c hd m b)

end ArcRates
#print axioms ArcRates.strict_threshold
#print axioms ArcRates.strict_window_exists