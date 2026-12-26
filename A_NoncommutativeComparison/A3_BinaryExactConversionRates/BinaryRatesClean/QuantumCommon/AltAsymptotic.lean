import QuantumCommon.AltEdgeCut
import QuantumCommon.AltQuadSpeed

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Filter Topology Real

def altEdgeConstant : ℝ := 3 * log 3 / 4 - log 2

def altEdgeLoss (N : ℕ) : ℝ :=
  log (altOpt altEdgeSource altEdgeTarget) -
    log (altCut altEdgeSource altEdgeTarget (winNetNat N))

theorem altEdge_scaled :
    Tendsto (fun N : ℕ => (N:ℝ)*altEdgeLoss N) atTop (𝓝 altEdgeConstant) := by
  have hd : HasDerivAt altChord (log 3 * (3 : ℝ)^ (1:ℝ) / (1 + (3 : ℝ)^(1:ℝ))) 1 := by
    have hp := (hasDerivAt_id' (1:ℝ)).const_rpow (by norm_num : (0 : ℝ) < 3)
    have hh := ((hp.const_add 1).div_const 2).log
      (show (1 + (3 : ℝ) ^ (1:ℝ)) / 2 ≠ 0 by positivity)
    unfold altChord
    simpa only [mul_one, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] using hh
  let f : ℝ → ℝ := fun t => altChord t / t
  have hf : HasDerivAt f altEdgeConstant 1 := by
    have h := hd.div (hasDerivAt_id' (1:ℝ)) (by norm_num)
    convert h using 1
    simp [altEdgeConstant,altChord_one]
    ring
  have ht : Tendsto (fun n : ℕ => 1 - 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have he := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp ht
  rw [dslope_same,hf.deriv] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  simp only [Function.comp_apply,dslope_of_ne f (show 1 - 1/(N:ℝ) ≠ 1 by
    linarith [one_div_pos.mpr hp]),slope_def_field,f,altEdgeLoss,altEdge_opt,
    altEdge_formula hN,altChord_one,div_one]
  rw [show 1 - 1/(N:ℝ) - 1 = -(1/(N:ℝ)) by ring,div_neg,one_div (N:ℝ),div_inv_eq_mul]
  ring

theorem altEdgeConstant_pos : 0 < altEdgeConstant := by
  refine altDefect_pos.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds altEdge_scaled ?_)
  filter_upwards [eventually_ge_atTop 2] with N hn
  have h := (div_le_iff₀ (by exact_mod_cast (by omega : 0 < N) : 0 < (N:ℝ))).mp (altEdge_lower hn)
  exact h.trans_eq (mul_comm _ _)

theorem altEdge_order :
    ∃ a b : ℝ, 0 < a ∧ ∀ N : ℕ, 2 ≤ N →
      a / N ≤ altEdgeLoss N ∧ altEdgeLoss N ≤ b / N := by
  obtain ⟨b,_,h⟩ := altQuadSpeed altEdgePair_state altEdgeTarget_state altEdgeSource altEdgeTarget
  exact ⟨altDefect,b,altDefect_pos,fun _ hn => ⟨altEdge_lower hn,h _ hn⟩⟩

end QuantumCommon
