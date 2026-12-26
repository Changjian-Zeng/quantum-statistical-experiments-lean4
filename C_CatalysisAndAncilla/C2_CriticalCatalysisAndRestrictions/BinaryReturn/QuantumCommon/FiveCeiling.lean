import QuantumCommon.Unified
import QuantumCommon.CriticalYield

/-! An exact fixed auxiliary block already gives a lower bound on its
asymptotic rate by reuse. Full support excludes any increase of that rate. -/
namespace QuantumCommon
open Matrix QuantumCritical
open scoped ComplexOrder MatrixOrder

theorem faithful_slope_bound {h a b d : ℕ} (X : Experiment h a) (Y : Experiment h b)
    (K : Experiment h d) (hb : 0 < b)
    (hx : IsFaithfulExperiment X) (hi : Function.Injective X)
    (hy : IsValidExperiment Y) (hk : FaithfulAux K)
    {r : ℝ} (hr : 0 ≤ r) (hu : r ∈ upperBounds (blockSlopes (plainBlocks X Y))) :
    r ∈ upperBounds (blockSlopes (fixedBlocks X Y K)) := by
  let v : Fin d → ℂ := fun _ => 1
  have hv : v ≠ 0 := by
    intro e
    exact one_ne_zero (congrFun e ⟨0, hk.1⟩ : (1 : ℂ) = 0)
  have hs : ∀ i, ∃ u, K i *ᵥ u = v := by
    intro i
    refine ⟨(K i)⁻¹ *ᵥ v, ?_⟩
    have hu' := (Matrix.isUnit_iff_isUnit_det _).mp (hk.2 i).1.isUnit
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu', one_mulVec]
  have hX := (center_faithful_iff X).mpr ((critical_faithful_iff X).mp hx)
  have hY := (center_valid_iff Y).mpr ((critical_valid_iff Y).mp hy)
  have hK := (center_faithful_iff K).mpr hk.2
  have he := CatalystCenterPetz.no_catalytic_gain_of_common_support_vector
    hk.1 hb X hX hi Y hY K hK.isValid hv hs
  rw [(fixed_rate_forms X Y K hX.isValid hY).1, (plain_rate_forms X Y hX.isValid hY).1] at he
  intro x hx'
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  refine le_trans (le_sSup (Set.mem_image_of_mem ENNReal.ofReal hx')) ?_
  rw [he]
  apply sSup_le
  rintro _ ⟨z, hz, rfl⟩
  exact ENNReal.ofReal_le_ofReal (hu hz)

theorem five_ceiling (n m : ℕ) (hn : 1 ≤ n) {d : ℕ} (K : Experiment 2 d)
    (hk : FaithfulAux K) (hf : fixedBlocks X5 Y5 K n m) : m ≤ n := by
  have hi : Function.Injective X5 := by
    have hne : X5 0 ≠ X5 1 := by
      intro e
      exact noncommuting_X5_and_Y5.1 (by rw [e])
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne e).elim
    · exact (hne e.symm).elim
    · rfl
  have hu : (1 : ℝ) ∈ upperBounds (blockSlopes (plainBlocks X5 Y5)) := by
    rintro _ ⟨p, q, hp, h, rfl⟩
    apply (div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p)).mpr
    rw [one_mul]
    exact_mod_cast ((critical_yields p q hp).1.mp h).le
  have hb := faithful_slope_bound X5 Y5 K (by decide) isFaithful_X5 hi
    isFaithful_Y5.isValid hk zero_le_one hu
  have hq : (m : ℝ) / n ≤ 1 := hb ⟨n, m, hn, hf, rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  rw [div_le_iff₀ hn', one_mul] at hq
  exact_mod_cast hq

end QuantumCommon
